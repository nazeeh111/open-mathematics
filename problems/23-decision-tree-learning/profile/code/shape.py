"""Audits for the simultaneous minimax curve in disjoint-xor.tex.

One representative of each realizable truth table is retained. Validation
of the selected junta uses all input assignments, independent of the
cell-by-cell estimates. No external modules are required.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import sys

from check import evaluate, require


@cache
def leaves(tree):
    return 1 if isinstance(tree, int) else leaves(tree[1])+leaves(tree[2])


@cache
def mean(tree):
    if isinstance(tree, int):
        return Q(tree)
    return (mean(tree[1])+mean(tree[2]))/2


@cache
def used(tree):
    if isinstance(tree, int):
        return frozenset()
    return used(tree[1]) | used(tree[2]) | {tree[0]}


def subs(variables):
    for j in range(len(variables)+1):
        yield from combinations(sorted(variables), j)


def projection(tree, visible):
    """Return the signed count in each fiber of the observed local bits."""
    positions = sorted(used(tree))
    observed = sum(1 << i for i in visible if i in positions)
    counts = Counter()
    for subset in subs(positions):
        x = sum(1 << i for i in subset)
        counts[x & observed] += evaluate(tree, x)
    return observed, counts


def trees(n, cap):
    """Generate all realizable truth tables, allowing sharing across branches."""
    whole = (1 << (1 << n)) - 1
    masks = [sum(1 << x for x in range(1 << n) if x >> j & 1) for j in range(n)]

    @cache
    def rec(available, s):
        if s == 1:
            return {0: -1, whole: 1}
        result = {}
        for j in available:
            free = tuple(v for v in available if v != j)
            for a in range(1, s):
                for left, l in rec(free, a).items():
                    for right, r in rec(free, s-a).items():
                        if left == right:
                            continue
                        truth = (left & ~masks[j]) | (right & masks[j])
                        result.setdefault(truth, (j, l, r))
        return result

    out = {}
    for s in range(1, cap+1):
        for truth, tree in rec(tuple(range(n)), s).items():
            out.setdefault(truth, tree)
    return out


def split(root, k):
    cells = []

    def visit(tree, depth):
        if isinstance(tree, int) or not depth:
            i = len(cells)
            cells.append((tree, 1 << depth))
            return i
        return (tree[0], visit(tree[1], depth-1), visit(tree[2], depth-1))
    return visit(root, k), cells


def prune(prefix, marked):
    if isinstance(prefix, int):
        return prefix if prefix in marked else None
    j, a, b = prefix
    left, right = prune(a, marked), prune(b, marked)
    if left is None:
        return right
    if right is None:
        return left
    return (j, left, right)


def witness(n, tree):
    """Construct and check the junta of Proposition 2.1."""
    k = n.bit_length() - 1
    L = 1 << k
    x = Q(n, L)
    price = max(x-1, x/4)
    prefix, cells = split(tree, k)
    marked = {}
    for i, (local, _) in enumerate(cells):
        if leaves(local) not in (2, 4) or mean(local):
            marked[i] = 0, {0: mean(local)}
    require(marked, "no leaf above the cutoff")
    initial = len(marked)
    active = set()
    stages = 0
    while True:
        route = prune(prefix, marked)
        previous, active = active, used(route)
        require(previous <= active, "lost a branching variable")
        updates = {}
        for i, (local, _) in enumerate(cells):
            if i in marked:
                continue
            mask, counts = projection(local, active)
            if any(counts.values()):
                updates[i] = mask, counts
        if not updates:
            break
        stages += 1
        marked.update(updates)
    b = max(1, len(active))
    require(b <= len(marked), "prefix cost")
    total = Q()
    for i, (local, mass) in enumerate(cells):
        if i in marked:
            mask, counts = marked[i]
            require(all(not mask >> j & 1 or j in active for j in used(local)),
                    "predictor outside the junta")
            if not mask:
                agreement = abs(mean(local))
            else:
                agreement = Q(sum(map(abs, counts.values())), 1 << len(used(local)))
        else:
            agreement = Q()
        score = x * mass * agreement - int(i in marked)
        require(score >= (x-1)*mass - price*(leaves(local)-mass), "cell cost")
        total += mass*agreement
    actual = 0
    for point in range(1 << n):
        mask, counts = marked[evaluate(route, point)]
        pred = 1 if counts[point & mask] >= 0 else -1
        actual += pred * evaluate(tree, point)
    corr = Q(actual, 1 << n)
    require(corr == total/L, "unselected biases or misrouting")
    require(corr-Q(b, n) >= (x-1)*(1-price)/x, "global score")
    return len(marked)-initial, stages


def audit_juntas():
    table = []
    for n in range(2, 6):
        cube = trees(n, n)
        for truth, tree in cube.items():
            require(sum(1 << x for x in range(1 << n) if evaluate(tree, x) > 0)
                    == truth, "representative")
            witness(n, tree)
        table.append(len(cube))
    # A chain of five new projections. Each marked cell exposes a new
    # branching coordinate needed in a different, previously ignored cell.
    step = lambda j: (j, -1, 1)
    chain = (0, (1, (3, -1, 1), (4, step(2), step(5))),
             (2, (5, 1, step(1)), (6, step(3), step(4))))
    require(leaves(chain) == 13, "chain size")
    require(witness(13, chain) == (5, 5), "chain closure")
    return dict(realizable=table, shared_chain_rounds=5, chain_inputs=1 << 13)


def local_score(tree, weight):
    best = Q()
    for S in subs(used(tree)):
        _, counts = projection(tree, S)
        peak = Q(sum(abs(v) for v in counts.values()), 1 << len(used(tree)))
        best = max(best, peak - len(S)/weight)
    return best


def mixture(t, x, values):
    """Exact two-type minimization from Section 5."""
    budget = x*t
    options = [v for i, v in values.items() if i <= budget]
    for l, h in combinations(range(1, 4*t + 1), 2):
        if l <= budget <= h:
            low = (h-budget) / (h-l)
            options.append(low*values[l]+(1-low)*values[h])
    return min(options)


def table_check():
    # On 1 <= x <= 4/3 the displayed six-leaf witness has score zero,
    # which handles the larger leaf budgets without enumeration.
    six = (0, (1, -1, 1), (2, (1, 1, -1), (3, -1, 1)))
    small = list(trees(4, 5).values())
    output = []
    for x in map(Q, ("1", "9/8", "5/4", "4/3")):
        t = 2
        values = {l: min(local_score(tree, x*t) for tree in small if leaves(tree) <= l)
                  for l in range(1, 6)}
        require(local_score(six, x*t) == 0, "six-leaf score")
        values.update({l: Q() for l in range(6, 9)})
        estimate = mixture(t, x, values)
        require(estimate/2 >= (x-1)*min(1-x/4, 2-x)/(2*x), "upper estimate")
        require(estimate/2-1/(x*t) <= (x-1)*(2-x)/(2*x), "lower estimate")
        output.append(dict(x=str(x), scores=list(map(str, values.values())),
                           U=str(estimate)))
    return output


def mass_curve(L, n, b):
    return min(Q(1), Q(b, L), Q(b+2*L-n, 2*L))


def check_rounding():
    count = 0
    for j in range(6, 130):
        L = 1 << j
        candidates = {L, L+1, L*4//3, L*4//3+1, L*3//2, isqrt(2*L*L), 2*L-1}
        if j <= 10:
            candidates.update(range(L, 2*L))
        for n in candidates:
            q = 1 << (j//3)
            d = q*q
            s = L//d
            longer = (n-L)//s
            N = L + s*longer
            require(s >= q and longer < d and N <= n < N+s, "rounding")
            x = Q(n, L)
            target = (x-1)*(2-x)/(2*x)
            lower = (x-1)*min(2-x, 1-x/4)/(2*x)
            require(Q(min(n-L, 2*L-n), 4*n) <= lower <= target, "sandwich")
            require(x < Q(4, 3) or target == lower, "closed part of curve")
            for b in {0, 2*L-n, 2*L-N, N, n}:
                a = mass_curve(L, n, b)
                require(a <= mass_curve(L, N, b) <= a + Q(1, 2*d), "envelope")
                require((a-Q(b, n))/2 <= target, "breakpoint maximum")
            require((mass_curve(L, n, 2*L-n)-Q(2*L-n, n))/2 == target,
                    "breakpoint not attained")
            count += 1
    return count


def report():
    return dict(juntas=audit_juntas(), local_table=table_check(),
                mixed_dimensions=check_rounding())


if __name__ == "__main__":
    data = report()
    record = json.dumps(data, sort_keys=True, indent=2) + "\n"
    output = Path(__file__).with_name("shape.json")
    if sys.argv[1:] == ["--write"]:
        output.write_text(record)
    require(output.read_text() == record, "record mismatch")
    print(data)
