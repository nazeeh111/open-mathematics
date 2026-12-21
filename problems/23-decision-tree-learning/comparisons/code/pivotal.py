"""Learning from uniform observations by dynamic programming on partial inputs.

Public entry points use two independent batches from the caller. A batch
is a mapping (word, Boolean label) -> multiplicity; it can be a Counter.
Use fresh batches for feature selection and for fitting. A truth-table
histogram is useful for testing the exact population calculations.
"""
from fractions import Fraction
from itertools import combinations
from math import ceil

from compare import bits


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask


def integer_log(x):
    """Ceiling of log_2(x) for a rational x >= 1."""
    return (ceil(x)-1).bit_length()


def sizes(n, s, eps, filtered=True):
    """Sufficient counts for independent uniform samples.

    For the general-target query version the first count is the number
    of independent uniform words. All n edges are read at each word.
    """
    if n < 1 or s < 1 or not 0 < eps < 1:
        raise ValueError("require n,s >= 1 and 0 < eps < 1")
    eps = Fraction(eps)
    tol = eps/(256*s*(n+1)) if filtered else eps/(32*s)
    train = ceil(8*(6+2*n+2*integer_log(n+1))/tol**2)
    fresh = ceil(8*(4+s*(4+integer_log(n+1)))/eps**2)
    return train, fresh


def fit(n, s, cells, fresh, variables=None):
    """Smallest empirical loss for each cell and budget, allowing a
    test only at listed cells. Missing states may still carry a leaf.
    """
    if variables is None:
        variables = (1 << n)-1
    table = {}

    def constant(cell):
        mask, value = cell
        a = b = 0
        for (x, y), count in fresh.items():
            if x & mask == value:
                if y:
                    a += count
                else:
                    b += count
        return (min(a, b), bool(b < a))

    for mask, value in sorted(cells, reverse=True):
        cell = mask, value
        row = [None] + [constant(cell)]*s
        for bit in bits(variables & ~mask):
            rows = []
            for v in (value, value | bit):
                child = (mask | bit, v)
                if child in table:
                    rows.append(table[child])
                else:
                    rows.append([None]+[constant(child)]*s)
            left, right = rows
            for budget in range(2, s+1):
                if row[budget][0] == 0:
                    continue
                for a in range(1, budget):
                    u, lo = left[a]
                    v, hi = right[budget-a]
                    if u+v < row[budget][0]:
                        row[budget] = u+v, (bit.bit_length()-1, lo, hi)
        table[cell] = row
    return table[0, 0][s]


def signal(train, j):
    """Signed weights whose sum on any subcube omitting j estimates
    the unconditioned mass of pivotal j edges there, for increasing f.
    """
    return {x: (2 if x & j else -2)*count
            for (x, y), count in train.items() if y and count}


def soft(n, s, eps, width, delta, train, fresh):
    """Estimate large influences and find the best small empirical tree."""
    eps, delta = Fraction(eps), Fraction(delta)
    if width < 1 or not 0 < delta <= 1:
        raise ValueError("invalid list parameters")
    tau = eps/(16*s)
    d = integer_log((s if delta == 1 else s*s)/tau)
    cap = width*(1+ceil(d/delta))
    size = train.total()
    selected = sum(j for j in bits((1 << n)-1)
                   if abs(sum(signal(train, j).values())) > 2*tau*size)
    if selected.bit_count() > cap:
        return False, dict(aborted=True)
    cells = {(mask, b) for mask in subsets(selected) for b in subsets(mask)}
    loss, tree = fit(n, s, cells, fresh, selected)
    return tree, dict(aborted=False, variables=selected.bit_count(),
                      states=len(cells), loss=loss)


def edge_data(n, words, oracle):
    """Query both endpoints. Labels on the words themselves are shared."""
    total = words.total()
    base = {x: oracle(x) for x in words}
    data = {}
    for j in bits((1 << n)-1):
        data[j] = {x: count for x, count in words.items()
                   if count and base[x] != oracle(x ^ j)}
    return total, data


def filters(n, s, eps, k, total, data):
    """Generate states. Coordinates and their assignments are bit masks."""
    eta = Fraction(eps)/(8*s)
    gamma = eta/(32*(n+1))
    limit = integer_log(4/eta)
    whole = (1 << n)-1
    cells = {(0, 0)}
    for j in bits(whole):
        rest = whole ^ j
        for length in range(min(k, n-1)+1):
            for where in combinations(bits(rest), length):
                mask = sum(where)
                for value in subsets(mask):
                    obs = [(x, count) for x, count in data[j].items()
                           if x & mask == value]
                    mass = sum(c for x, c in obs)
                    if abs(mass) < 3*eta*total/4:
                        continue
                    fixed = chosen = 0
                    for i in bits(rest):
                        hi = sum(c for x, c in obs if x & i)
                        lo = mass-hi
                        low_rare = abs(lo) <= gamma*total
                        high_rare = abs(hi) <= gamma*total
                        if low_rare and high_rare:
                            break
                        if low_rare or high_rare:
                            fixed |= i
                            if low_rare:
                                chosen |= i
                    else:
                        if fixed.bit_count() <= limit:
                            cells.update((m, chosen & m) for m in subsets(fixed))
    return cells


def isolated(n, s, eps, k, train, fresh, oracle=None):
    """If oracle=None, train consists of labeled examples from a unate
    target. Otherwise train counts unlabeled uniform words. In either
    case fresh supplies independent labeled examples for the last pass.
    """
    if k < 0:
        raise ValueError("negative isolation bound")
    if oracle is None:
        total = train.total()
        data = {j: signal(train, j) for j in bits((1 << n)-1)}
    else:
        total, data = edge_data(n, train, oracle)
    cells = filters(n, s, eps, k, total, data)
    loss, tree = fit(n, s, cells, fresh)
    return tree, dict(states=len(cells), loss=loss)
