"""Small exact checks of reservation order, reuse and deferred schedules.

From a separate fresh-context Codex review. Run from the problem directory.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations, combinations, combinations_with_replacement
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("assertions required")
# Hypergeometric probability for all choices of two reserved ranks and both
# roles. Any ranks released (unconsumed) stay in the next reservation order.
perms = list(permutations(range(6)))
signatures = set(permutations([0, 0, 1, 1]))
late = 0
for use in product((0, 1), repeat=4):
    available = list(range(6))
    chosen = []
    released = set()
    for d in use:
        held = available[:2]
        chosen.append(held[d])
        late += held[d] in released
        released.add(held[1 - d])
        available.remove(held[d])
    for roles in signatures:
        ok = 0
        for p in perms:
            # labels 0,1 group A and 2,3 group B, the others spare
            assigned = {p[i]: r for i, r in zip(chosen, roles)}
            if (
                set(assigned) == {0, 1, 2, 3}
                and assigned[0] + assigned[1] == 1
                and assigned[2] + assigned[3] == 1
            ):
                ok += 1
        assert ok == 32 and F(ok, 720) == F(comb(2, 1) ** 2, comb(6, 2) * comb(4, 2))
print(
    "Rank tests",
    16 * len(signatures) * 720,
    "permutations incl reused releases",
    late,
    "success probability 2/45",
)


# Exact factorial cancellation for every possible short batch profile,
# including absence, first-only, double-only and repeated types.
def multinomial(cs):
    return factorial(sum(cs)) // prod(map(factorial, cs))


nprofile = 0
for pools, W in [(1, 4), (2, 3), (2, 4)]:
    kinds = list(product(range(1, pools + 1), range(2)))
    space = [()] + [(a,) for a in kinds] + list(product(kinds, repeat=2))
    for sigs in combinations_with_replacement(space, W):
        first = Counter(s[0] for s in sigs if s)
        both = Counter(s for s in sigs if len(s) == 2)
        all_types = Counter(x for s in sigs for x in s)
        first_pool = Counter(s[0][0] if s else 0 for s in sigs)
        multiplicity = multinomial(first_pool.values())
        for a in kinds:
            subsequent = Counter(s[1][0] if len(s) == 2 else 0 for s in sigs if s and s[0] == a)
            multiplicity *= multinomial(subsequent.values())
        for i in range(1, pools + 1):
            roles = [(i, t) for t in (0, 1)]
            multiplicity *= multinomial([first[x] for x in roles])
            for a in kinds:
                multiplicity *= multinomial([both[a, x] for x in roles])
            assert all(first[x] + sum(both[a, x] for a in kinds) == all_types[x] for x in roles)
        assert multiplicity == multinomial(Counter(sigs).values())
        nprofile += 1
print("Factorial cancellation profiles", nprofile)
# Deferred schedule test. The proposed instructions select rows which in turn
# determine their physical slots. All other address entries are ignored.
P = [F(i + 1, 9) for i in range(6)]


def prob(i, z):
    return P[i] if z else 1 - P[i]


proposals = []
for supply, request, choice in product((0, 1), (0, 1), range(3)):
    i = (supply + request + choice) % 3
    j = 3 + ((i + request + 1) % 3)
    if i + 3 == j:
        continue
    # Private repetitions do not consume others' intervals. Distinct terminal
    # weights are indexed by choice as well as both proposals.
    proposals.append((i, j, supply, request, F(1, 3 ** (choice + supply + request))))
wanted = sum(prob(i, a) * prob(j, b) * v for i, j, a, b, v in proposals)
got = F(0)
for word in product((0, 1), repeat=6):
    got += prod(prob(i, b) for i, b in enumerate(word)) * sum(
        v for i, j, a, b, v in proposals if word[i] == a and word[j] == b
    )
assert got == wanted
print("Deferred slot schedule expectation", got)
# A small two-batch model of the alignment lemma in one pool.
# Each batch has three copies and signatures PP,PQ,QQ. Three children request
# one P and one Q per step, with rank releases. Substitutes take the missing
# previous batch in step 1. Each child entry can separate only at its parent or
# private part. The main (right) request's ordinal depends on its own role.
# Codes here shrink to one letter per interval and suppress fixed coordinates.
FILL = 7


def sep(x, y):
    return any(
        a != FILL and b != FILL and (a - b) % 7 in (2, 3, 4, 5) for a, b in zip(x, y, strict=True)
    )


def match(selection):
    # Abstract labels for current firsts 0,1,2, previous seconds 3,4,5,
    # and spares 6,7,8. A child has three held ranks, consuming two.
    order = [0, 2, 1, 3, 5, 4, 6, 7, 8]
    assigned = {}
    for j, d in enumerate(selection):
        hold = order[:3]
        ranks = [(0, 2), (0, 2), (0, 1)][j]
        for c, z in zip(ranks, (d, 1 - d)):
            k = hold[c]
            assert k not in assigned
            assigned[k] = z
            order.remove(k)
    assert order == [6, 7, 8]
    return tuple(assigned[i] for i in range(6))


def valid(selection):
    return sum(selection[:3]) == 1 and sum(selection[3:5]) == 1 and selection[5] == 1


steps = [(s, match(s)) for s in product((0, 1), repeat=3) if valid(match(s))]
assert len(steps) == 4


# Each role has a unique joint codeword for a given address. In even places,
# P/Q pairs can separate only at a parent. In odd places only at a private
# interval. For both choices, the requesting letters 1,2 are confusable.
def pieces(role, private):
    return (1 + role, (2 if role else int(private)), 2 * role if private else FILL)


for mode in [0, 1]:
    assert sep(pieces(0, mode), pieces(1, mode))


def model(mode):
    code = []
    for (a, m), (b, n) in product(steps, steps):
        first = m[:3] + n[:3]
        prev = [i for i in range(3) if not first[i]] + [i for i in range(3) if first[i]]
        last = [i for i in range(3, 6) if not first[i]] + [i for i in range(3, 6) if first[i]]
        owner = [0, 1, 2, 6, 7, 8, 3, 4, 5, *prev]  # three substitutes 6,7,8
        written = [[FILL] * 3 for _ in range(9)]
        child = []
        for j, r in enumerate(m + n):
            i = owner[j]
            mark = 0 if j < 9 else 1 + first[i]
            assert written[i][mark] == FILL
            dest = [0, 1, 2, 4, 5, 3][j % 6]  # fixed physical-slot permutation for children
            role, at_parent, private = pieces(r, (dest + mode) % 2)
            written[i][mark] = at_parent
            child.extend([(dest + mode) % 2, role, private])
        for i, r in zip(last, [0, 1, 1]):
            written[i][1 + first[i]] = 2 * r
        assert all(sum(q != FILL for q in y) == 2 for y in written[:6])
        for ids in combinations(range(6), 3):
            root = []
            own = []
            for i in range(6):
                role = int(i in ids)
                own_req, at_root, private = pieces(role, (i + mode) % 2)
                # A singleton at an earlier slot changes the request's ordinal.
                # It never changes the slot-2 joint code.
                own.extend([0 if role else FILL, own_req, private])
                root.append(at_root)
            code.append(tuple(root + sum(written, []) + own + child))
    return code


for mode in range(2):
    code = model(mode)
    assert len(code) == 320 and all(sep(x, y) for x, y in combinations(code, 2))
    assert any(not sep(x[6:], y[6:]) for x, y in combinations(code, 2))
print(
    "Two-stage toy, distinct schedules 2, all separated pairs",
    2 * comb(320, 2),
    "including root-only separation",
)
