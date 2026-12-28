"""Explicit finite examples on the uniform cube, including repeated queries.

In the two-row example the only slot stores one of the four column pairs.
Mask {i} and the constraint forbidding i give one impossible test per i.
Its incident rows are the other three symbols. Every two tests intersect,
so pointer uniqueness already enforces disjointness without further batches.
"""
from itertools import combinations, product


def check(p, label):
    if not p:
        raise ValueError(label)


# Four assignment symbols, eight pointer bits and six pair comparisons.
ROWS = range(4)
PAIRS = list(combinations(ROWS, 2))
SIGN = 14
DUMMY = 15
N = 1 << 10


def event(i):
    literals = {}
    for j in ROWS:
        if i != j:
            for k in range(2):
                literals[2*j+k] = i >> k & 1
    for t, (a, b) in enumerate(PAIRS, start=8):
        # Bit 0 declares a the winner. An incident row must beat i.
        if i == a or i == b:
            literals[t] = int(i == a)
    return literals


def hold(literals, x):
    return all((x >> j & 1) == b for j, b in literals.items())


def read(G, x):
    """Decide which edge to inspect without passing G to the selector."""
    i = SELECT[x % (1 << SIGN)]
    flip = i is not None and ((G >> i) & 1) == 0
    return int(flip) ^ (x >> SIGN & 1)


TERMS = [event(i) for i in ROWS]


def select(x):
    # The input to this procedure has no information about the graph.
    active = [i for i in ROWS if hold(TERMS[i], x)]
    check(len(active) <= 1, "two active terms")
    return active[0] if active else None


SELECT = tuple(select(x) for x in range(1 << SIGN))


def charge(j, bit):
    if j < 8:
        return j // 2
    if j < SIGN:
        return PAIRS[j - 8][1 - bit]
    return None


def pin_test(i, b, t, other=0):
    return (i, other, t) if b else (i, t, other)


def conjunction(literals, yes=1, no=0):
    for i, b in reversed(literals):
        yes = pin_test(i, b, yes, no)
    return yes


def replace(t, fn):
    if type(t) is int:
        return fn(t)
    j, l, r = t
    return j, replace(l, fn), replace(r, fn)


def realize(G, row):
    """An exact tree given one actual solution to the two-row graph."""
    check(G >> row & 1, "provided row is not a solution")
    def pointer(k, v):
        if k < 2:
            return (2*row+k, pointer(k+1, v), pointer(k+1, v+(1 << k)))
        if G >> v & 1:
            return 0
        return conjunction([(j, b) for j, b in TERMS[v].items() if charge(j, b) != row
                            or j >= 8])
    raw = pointer(0, 0)
    return SIGN, raw, replace(raw, lambda b: 1-b)


def run(t, x):
    while type(t) is tuple:
        t = t[1 + (x >> t[0] & 1)]
    return t


def size(t):
    if type(t) is int:
        return 1, 0
    l, d = size(t[1])
    r, e = size(t[2])
    return l + r, 1 + max(d, e)


def reached(t, pins, length=0):
    """Enumerate just consistent paths. The original length is a negative control."""
    if type(t) is int:
        yield pins, t, length
        return
    j, l, r = t
    if j in pins:
        yield from reached(t[1+pins[j]], pins, length+1)
    else:
        for bit, subtree in enumerate((l, r)):
            yield from reached(subtree, {**pins, j: bit}, length+1)


def decode(G, t, cap, raw_depth=False, winner=False):
    """Extract candidates from the output tree, without a promised solution."""
    for pins, label, depth in reached(t, {SIGN: 0}):
        if label or (depth if raw_depth else len(pins)-1) > cap:
            continue
        charged = {charge(j, bit ^ int(winner and 8 <= j < SIGN))
                   for j, bit in pins.items() if j < SIGN}
        if any(not (G >> i & 1) and not (charged - {i}) for i in ROWS):
            continue
        for row in sorted(charged):
            if G >> row & 1:
                return row
    return None


def noisy(t, cap):
    # Flip exactly the cylinder where the first ten raw variables all vanish.
    t = replace(t, lambda bit: conjunction(list(enumerate([0]*10)), 1-bit, bit))
    def pad(b):
        u = t
        for _ in range(cap + 1):
            u = pin_test(DUMMY, b, u, 1)
        return u
    return DUMMY, pad(0), pad(1)


def graph_case():
    for i in ROWS:
        check(len(TERMS[i]) == 9, "primary width")
        check(SELECT.count(i) == 32, "primary mass")
    wrong = total = 0
    for i, term in enumerate(TERMS):
        for j, bit in term.items():
            # A conflicting pin must charge a row other than the forbidden pair i.
            check(charge(j, bit ^ 1) != i, "incorrect charge")
            if j >= 8:
                wrong += charge(j, bit) == i
            total += 1
    check(wrong == 12, "wrong-endpoint control")
    count = tests = 0
    for G in range(16):
        trees = [realize(G, u) for u in ROWS if G >> u & 1]
        for t in trees:
            leaves, depth = size(t)
            check(leaves <= N and depth <= 10, "promise")
        for x in range(1 << SIGN):
            pick = x | (1 << SIGN)
            y = read(G, x)
            check(read(G, pick) == 1-y, "sign balance")
            # Compute all four registers independently and check every contender.
            expected = any(
                not (G >> i & 1)
                and all((x >> (2*j) & 3) == i for j in ROWS if j != i)
                and all(pair[x >> pos & 1] != i for pos, pair in enumerate(PAIRS, 8)
                        if i in pair) for i in ROWS)
            check(expected == y, "query")
            for t in trees:
                check(run(t, x) == y and run(t, pick) == 1-y, "YES tree")
                tests += 2
            count += 2
    graph, cap = 4, 14
    exact = realize(graph, 2)
    t = noisy(exact, cap)
    check(size(t)[0] > N, "output need not meet the promise's leaf budget")
    errors = sum(run(t, x) != read(graph, x) for x in range(1 << 16))
    check(errors*N == 1 << 16, "boundary error")
    check(sum(1 << (16-len(p)) for p, _, _ in reached(t, {})) == 1 << 16,
          "reachable mass")
    check(decode(graph, t, cap) == 2, "failed extraction at equality")
    check(decode(graph, t, cap, raw_depth=True) is None, "length-only control")
    for G in range(16):
        a = decode(G, t, cap)
        check(a is None or G >> a & 1, "unverified false positive")
    return dict(graphs=16, truth_values=count, tree_values=tests,
                pin_literals=total, wrong_endpoint_failures=wrong, exact=list(size(exact)),
                output=list(size(t)), consistent_leaves=sum(1 for _ in reached(t, {})),
                minimum_length=min(d for p, y, d in reached(t, {SIGN: 0})),
                cap=cap, decoded=decode(graph, t, cap),
                errors=errors, enumerated_points=1 << 16, dimension=N)


def repairs():
    # Three rows. Missing exactly the nine edges from the first row to the
    # second. Adding any one gives a YES instance and these repairs are disjoint.
    result = []
    E = range(9)
    for q in (1, 2, 3):
        passed = failures = majority = 0
        for s in range(q+1):
            for pins in combinations(E, s):
                # The query requires all pins absent. At the unmodified
                # graph it is true. Exactly these repairs can turn it off.
                for J in combinations(E, q+1):
                    check(any(i not in pins for i in J), "coverage by repaired functions")
                    passed += 1
                for J in combinations(E, q):
                    failures += not any(i not in pins for i in J)
                for J in combinations(E, 2*q+1):
                    check(sum(i not in pins for i in J) > q, "transcript majority")
                    majority += 1
        check(failures > 0, "too few repairs")
        result.append(dict(q=q, success=passed, one_fewer_failures=failures, majority=majority))
    return result


def large_q_example():
    """All row pairs between rows 1 and 2, or between rows 1 and 3."""
    h, q, raw = 3, 9, 11
    m = (1 << q) - 1
    def clique(a, b, c):
        return (1 << (h*a+b)) | (1 << (q+h*a+c)) | (1 << (2*q+h*b+c))
    minimal = {clique(*w) for w in product(range(h), repeat=h)}
    check(len(minimal) == h**h, "minimal clique count")
    misses = [m, m << q]
    check(all(x.bit_count() == q for x in misses), "large-q locality")
    check(all(all(G & S for S in misses) for G in minimal), "YES guard")
    # Adding edges to a minimal clique preserves both intersections.
    G = 1
    for signed in range(1 << (raw + 1)):
        parity = (signed >> 1).bit_count() % 2
        y = (signed & 1) ^ int(G & misses[parity] == 0)
        check(y == signed.bit_count() % 2, "NO parity")
    # Flipping any coordinate of parity changes the answer. Every consistent
    # leaf therefore fixes every coordinate and contains a single input.
    depth, leaves = raw+1, 1 << (raw+1)
    check(depth > q+2 and leaves > 2*2**(q+1), "range restriction")
    return dict(h=h, q=q, minimal_yes=len(minimal), yes_depth=1, no_depth=depth,
                no_leaves=leaves, signed_inputs=leaves)


def verify():
    return dict(cube=graph_case(), repairs=repairs(), large_q=large_q_example())


if __name__ == "__main__":
    print(verify())
