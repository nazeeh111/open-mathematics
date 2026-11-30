"""Generated-subgroup prefix lower bound in degree eight."""

from functools import lru_cache
from itertools import combinations, product

import prefix_bound as previous
from alternating_bound import multiply, put, words


IDEAL = dict(previous.relations)
IDEAL[7] = previous.refined
IDEAL[8] = {}
words[8] = [
    w for w in product(range(4), repeat=8) if all(a != b for a, b in zip(w, w[1:]))
]
multiply.__globals__["index"][8] = {w: i for i, w in enumerate(words[8])}
IDENTITY = (0,) * 5


def reduce(vector, degree):
    for p, rel in sorted(IDEAL[degree].items(), reverse=True):
        if vector >> p & 1:
            vector ^= rel
    return vector


def mul(a, b):
    result = [x ^ y for x, y in zip(a, b)]
    for d in range(2, 6):
        for m in range(1, d):
            n = d - m
            if a[m - 1] and b[n - 1]:
                result[d - 1] ^= multiply(a[m - 1], m, b[n - 1], n)
    return tuple(reduce(x, d) for d, x in enumerate(result, 1))


def inverse(a):
    s = mul(a, a)
    return mul(mul(mul(s, s), s), a)


def marked(i):
    return IDENTITY if i is None else (1 << i, 0, 0, 0, 0)


def add_pair(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def basis_units():
    stored = {}

    def insert(unit):
        for d, v in enumerate(unit, 1):
            if v:
                key = d, 1 - v.bit_length()
                if key in stored:
                    return insert(mul(stored[key][1], unit))
                stored[key] = unit, inverse(unit)
                return

    for i in range(4):
        insert(marked(i))
    while True:
        ordered = [pair for _, pair in sorted(stored.items())]
        for j, (b, bi) in enumerate(ordered):
            insert(mul(b, b))
            for a, ai in ordered[:j]:
                insert(mul(mul(ai, bi), mul(a, b)))
        if len(ordered) == len(stored):
            break
    result = {d: [] for d in range(1, 6)}
    for (degree, _), (unit, _) in sorted(stored.items()):
        result[degree].append(unit)
    return result


def bracket(a, m, b, n):
    return multiply(a, m, b, n) ^ multiply(b, n, a, m)


def eliminate(columns):
    pivots = {}
    kernel = []
    for degree, unit, image in columns:
        while image:
            p = image.bit_length() - 1
            if p not in pivots:
                pivots[p] = image, unit
                break
            row, direction = pivots[p]
            image ^= row
            unit = add_pair(unit, direction)
        else:
            kernel.append((degree, unit))
    return pivots, kernel


def square_conditions(x, u):
    s3 = u[2]
    p4 = u[3] ^ multiply(x, 1, s3, 3)
    return (reduce(bracket(x, 1, s3, 3), 4) << len(words[5])) | reduce(
        bracket(x, 1, p4, 4), 5
    )


BASIS = basis_units()
print("Degree-five prefix dimensions:", [len(v) for v in BASIS.values()], flush=True)
DATA = {}
for i in range(4):
    x = 1 << i
    _, ker = eliminate(
        (d, u, square_conditions(x, u)) for d in (4, 3) for u in BASIS[d]
    )
    lift, top = eliminate((5, u, reduce(bracket(x, 1, u[4], 5), 6)) for u in BASIS[5])
    DATA[i] = ([(2, marked(j)) for j in range(4) if j != i] + ker + top, lift)


@lru_cache(maxsize=None)
def prefix(i, directions):
    x = 1 << i
    s = IDENTITY
    conjugator = []
    for d, u in directions:
        if d == 2:
            conjugator.append(u)
        else:
            s = add_pair(s, u)
    p3 = s[2]
    p5 = s[4] ^ multiply(x, 1, s[3], 4)
    image = reduce(bracket(x, 1, p5, 5) ^ multiply(p3, 3, p3, 3), 6)
    for p, (row, direction) in sorted(DATA[i][1].items(), reverse=True):
        if image >> p & 1:
            image ^= row
            s = add_pair(s, direction)
    unit = mul(marked(i), s)
    for g in conjugator:
        unit = mul(mul(g, unit), g)
    return (0,) + unit


def alternating(a, b):
    def sq_product(left, right):
        z = [0] * 7
        for d in range(2, 7):
            for m in range(1, d):
                n = d - m
                if left[m] and right[n]:
                    z[d] ^= multiply(left[m], m, right[n], n)
        result = 0
        for d in range(2, 7):
            if z[d] and z[8 - d]:
                result ^= multiply(z[d], d, z[8 - d], 8 - d)
        return result

    return sq_product(a, b) ^ sq_product(b, a)


grades = dict(previous.grades)
grades[7] = {p: v for p, v in previous.certificate.items() if p not in IDEAL[7]}


def degree_eight_span():
    basis = dict(IDEAL[8])
    for m in range(1, 5):
        n = 8 - m
        for a in grades[m].values():
            if m == n:
                put(basis, multiply(a, m, a, m))
            for b in grades[n].values():
                put(basis, bracket(a, m, b, n))
    return len(basis) - len(IDEAL[8])


for r in IDEAL[7].values():
    for letter in (1, 2, 4, 8):
        put(IDEAL[8], multiply(r, 7, letter, 1))
        put(IDEAL[8], multiply(letter, 1, r, 7))
print("Degree-eight inherited ideal dimension:", len(IDEAL[8]), flush=True)
print(
    "Inherited degree-eight bracket and square span:", degree_eight_span(), flush=True
)


def solve(raw, pivots, image):
    for p, (row, direction) in sorted(pivots.items(), reverse=True):
        if image >> p & 1:
            image ^= row
            raw = add_pair(raw, direction)
    return raw, image


quadratic_prefixes = [IDENTITY]
for u in BASIS[2]:
    quadratic_prefixes += [mul(q, u) for q in quadratic_prefixes]
for base in quadratic_prefixes:
    q = base[1]
    if not q or reduce(multiply(q, 2, q, 2), 4):
        continue
    lifts3, free3 = eliminate(
        (3, u, reduce(bracket(q, 2, u[2], 3), 5)) for u in BASIS[3]
    )
    base, rem = solve(base, lifts3, reduce(bracket(q, 2, base[2], 3), 5))
    if rem:
        continue
    lifts4, free4 = eliminate(
        (4, u, reduce(bracket(q, 2, u[3], 4), 6)) for u in BASIS[4]
    )
    for i in range(4):
        dirs = sorted(
            [(d, 0, u) for d, u in DATA[i][0]]
            + [(d - 1, 1, u) for d, u in free3 + free4]
        )
        for subset in previous.bounded_subsets(dirs, 2):
            a = prefix(i, tuple((d, u) for d, side, u in subset if side == 0))
            b = base
            for d, side, u in subset:
                if side == 1:
                    b = add_pair(b, u)
            b, _ = solve(
                b,
                lifts4,
                reduce(bracket(q, 2, b[3], 4) ^ multiply(b[2], 3, b[2], 3), 6),
            )
            put(IDEAL[8], alternating(a, (0,) + b))
print("Mixed pair dimension", len(IDEAL[8]), flush=True)
for i in range(4):
    for j in range(i, 4):
        a_dirs = DATA[i][0]
        b_dirs = DATA[j][0]
        dirs = sorted(
            (d, side, u)
            for side, values in enumerate((a_dirs, b_dirs))
            for d, u in values
        )
        for subset in previous.bounded_subsets(dirs, 4):
            a = prefix(i, tuple((d, u) for d, side, u in subset if side == 0))
            b = prefix(j, tuple((d, u) for d, side, u in subset if side == 1))
            put(IDEAL[8], alternating(a, b))


# A linear-zero factor starting in degree three contributes only its
# cubic part, and only against a factor with nonzero linear part.
cubics = [0]
for unit in BASIS[3]:
    cubics += [r ^ unit[2] for r in cubics]
for r in cubics:
    if reduce(multiply(r, 3, r, 3), 6):
        continue
    b = (0, 0, 0, r, 0, 0)
    for i in range(4):
        put(IDEAL[8], alternating((0,) + marked(i), b))

# If both linear components vanish, only their quadratic parts contribute.
quadratics = [0]
for unit in BASIS[2]:
    quadratics += [q ^ unit[1] for q in quadratics]
square_zero = [q for q in quadratics if not reduce(multiply(q, 2, q, 2), 4)]
for a, b in combinations(square_zero, 2):
    ab = multiply(a, 2, b, 2)
    ba = multiply(b, 2, a, 2)
    put(IDEAL[8], multiply(ab, 4, ab, 4) ^ multiply(ba, 4, ba, 4))
print("Degree-eight ideal dimension:", len(IDEAL[8]), flush=True)

print(
    "Class-eight lower dimensions:",
    [len(grades[d]) for d in range(1, 8)] + [degree_eight_span()],
)
