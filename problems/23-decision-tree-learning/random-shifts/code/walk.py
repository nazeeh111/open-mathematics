"""Walk on one truncated coefficient table, using no labels after initialization."""
from collections import Counter
from fractions import Fraction as F
from math import comb
import json
from paths import mobius, require, subsets


def cutoffs(s, eps):
    """Exact stop values from the paper, computed with rational arithmetic."""
    d = 1
    while s*F(2, 3)**d > eps/4096:
        d += 1
    bound = 512*s*2**d
    z = 1
    while bound*(d-1)**z >= d**z:
        z += 1

    def enough(t):
        if t < z:
            return False
        value, part = 1, 1
        for j in range(1, z):
            part = part*(t-j+1)//j
            value += part
        return value*3**d <= 2**(t+d)

    # Monotonicity follows by adding another independent coin.
    lo, hi = z-1, 4*z
    while not enough(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    require(enough(hi) and not enough(hi-1))
    return d, bound, z, hi


def initial(coeff, d, modulus=2, limit=None):
    cap = 6*d if limit is None else limit
    poly = {s: (w % modulus if modulus else w) for s, w in enumerate(coeff)
            if s.bit_count() < cap and (w % modulus if modulus else w)}
    marks = {s for s in poly if 0 < s.bit_count() < d}
    return poly, marks


def pin(poly, marks, bit, answer, modulus=2):
    nxt, tracked = Counter(), set()
    for support, weight in poly.items():
        if not answer and bit & support:
            continue
        remaining = support & ~bit
        nxt[remaining] += weight
        if remaining and support in marks:
            tracked.add(remaining)
    out = {s: (v % modulus if modulus else v) for s, v in nxt.items()
           if (v % modulus if modulus else v)}
    return out, tracked.intersection(out)


def choose(marks, d):
    if not marks:
        return None
    candidates = Counter()
    for s in marks:
        while s:
            candidates[s & -s] += 1
            s &= s-1
    return min((j for j, v in candidates.items() if d*v >= len(marks)), default=0)


def predictor(poly, marks, d, budget, modulus=2):
    """Produce an explicit tree for small cases. Indices here are bit masks."""
    bit = choose(marks, d)
    if bit is None:
        return int(bool(poly.get(0)))
    if not bit or budget == 0:
        return 0
    return (bit, *(predictor(*pin(poly, marks, bit, b, modulus), d, budget-1, modulus)
                   for b in (0, 1)))


def evaluate(tree, y):
    used = 0
    while type(tree) == tuple:
        bit, lo, hi = tree
        require(not (used & bit))
        used |= bit
        tree = hi if bit & y else lo
    return tree, used


def verify_one(a, table, d, y, state, truth, corr, budget, modulus, danger):
    poly, marks = state
    E = zeros = 0
    active = {s for s in truth if s.bit_count() >= d}
    high = any(not s & ~y for s in active)
    # Determine certificate size from scratch on every visited subcube.
    small = True
    cap = False
    misses = 0
    while True:
        value = table[a ^ (E & y)]
        free = len(table)-1-E
        small &= any(c.bit_count() < d and
                     all(table[a ^ (E & y) ^ u] == value for u in subsets(free ^ c))
                     for c in subsets(free))
        require(all(s not in truth or truth[s] == poly[s] for s in marks)
                if not danger else True)
        if not danger:
            keys = {s for s in truth.keys() | poly.keys() if s.bit_count() < d}
            require(all(truth.get(s) == poly.get(s) for s in keys))
        if not high:
            require(all(s == 0 or s in marks or s & ~y for s in poly))
        bit = choose(marks, d)
        if bit is None:
            output = int(bool(poly.get(0)))
            break
        if not bit:
            require(danger or not small)
            output, misses = 0, 1
            break
        if E.bit_count() == budget:
            output, cap = 0, True
            break
        require(not E & bit)
        ans = int(bool(y & bit))
        before = len(marks)
        poly, marks = pin(poly, marks, bit, ans, modulus)
        truth, _ = pin(truth, set(), bit, ans, modulus)
        require(d*len(marks) <= (d-1+ans)*before)
        E |= bit
        zeros += 1-ans
    require(output == corr[0] and E == corr[1])
    require(not cap or len(state[1])*(d-1)**zeros >= d**zeros)
    error = output != table[a ^ y]
    require(not error or not small or high or cap or danger)
    return int(error), misses, int(cap), int(high), int(not small), E.bit_count()


def small_tables():
    sums, tests, tcount = [0]*6, 0, 0
    for code in range(256):
        table = [(code >> x) & 1 for x in range(8)]
        for a in range(8):
            coeff = mobius([table[a ^ y] for y in range(8)])
            for d in (1, 2, 3, 4):
                for p in (0, 2, 3):
                    truth, _ = initial(coeff, 4, p)
                    state = initial(coeff, d, p)
                    budget = (code ^ a ^ d) % 5
                    tree = predictor(*state, d, budget, p)
                    tcount += 1
                    for y in range(8):
                        row = verify_one(a, table, d, y, state, truth,
                                         evaluate(tree, y), budget, p, False)
                        sums = [u+v for u, v in zip(sums, row)]
                        tests += 1
    return dict(traversals=tests, expanded_trees=tcount,
                by_column=dict(zip(("errors", "absent_split", "cap", "high_live",
                                    "above_certificate_cutoff", "probes"), sums)))


def omissions():
    # One high term cancels a low term after eleven ones have been read.
    coefficients = [0]*(1 << 12)
    coefficients[1] = coefficients[-1] = 1
    p, a = initial(coefficients, 2)
    full, _ = initial(coefficients, 2, limit=13)
    for i in range(1, 12):
        p, a = pin(p, a, 1 << i, 1)
        full, _ = pin(full, set(), 1 << i, 1)
    require(p == {1: 1} and not full)
    # Check the exceptional event at its actual two cutoffs, not only at toy limits.
    pairs = []
    for d in (1, 2, 3, 4):
        l = 6*d
        # Classify a pair by the number of ones of Y and of forbidden zero positions.
        bad = 0
        for j in range(5*d, l+1):
            for u in range(min(d, l-j)+1):
                bad += comb(l, j)*2**j*comb(l-j, u)
        require(F(bad, 4**l) <= F(2, 3)**d)
        pairs.append([d, bad, 4**l])
    return dict(term_lost_after_ones=11, large_event=pairs)


if __name__ == "__main__":
    print(json.dumps(dict(cubes=small_tables(), omissions=omissions(),
                          budgets=[dict(s=s, inverse_error=inv,
                                        d_M_z_depth=cutoffs(s, F(1, inv)))
                                   for s, inv in ((2, 4), (27, 64), (1024, 1024))]),
                     indent=2, sort_keys=True))
