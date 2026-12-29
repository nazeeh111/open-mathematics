"""Regenerate transitions.json from the earlier coordinate and cycle data.
Usage: python3 -B generate-transitions.py DIRECTORY
The directory contains catalogue.txt, singular.json, templates.txt and interior.txt.
Output goes to stdout. The full verifier reads transitions.json, empty.txt and catalogue.txt.
"""

import json
import sys
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import combinations
from math import lcm
from pathlib import Path

# The last two columns are the grid size and alignment denominator for a
# new drawing. Zero entries mean that an old seven-opening cap can be used.
DESIGNS = [
    (1, 52, 14, 55, 0, 0),
    (5, 54, 42, 23, 0, 0),
    (9, 54, 41, 34, 0, 0),
    (9, 54, 55, 42, 0, 0),
    (26744, 48, 58, 35, 0, 0),
    (36070, 48, 37, 22, 100000, 47),
    (36070, 48, 50, 50, 0, 0),
    (36070, 48, 62, 45, 100000, 47),
    (36070, 48, 66, 40, 0, 0),
    (56317, 48, 57, 50, 1000000, 257),
    (67628, 48, 4, 51, 100000, 103),
    (67628, 48, 5, 51, 100000, 47),
]


def rows(file):
    return [tuple(map(int, s.split())) for s in file.read_text().splitlines()]


def one(value):
    (item,) = value
    return item


def vset(*args):
    return frozenset(args)


def rotation(n, flat):
    assert len(flat) == 3 * n
    R = [flat[3 * i : 3 * i + 3] for i in range(n)]
    sites = {}
    for t, row in enumerate(R):
        assert len(set(row)) == 3 and t not in row and all(t in R[s] for s in row)
        for u in row:
            if (t, u) in sites:
                continue
            h = len(set(sites.values()))
            i, j = t, u
            while (i, j) not in sites:
                sites[i, j] = h
                i, j = j, R[j][(R[j].index(i) + 1) % 3]
            assert (i, j) == (t, u)
    T = [frozenset(sites[t, v] for v in row) for t, row in enumerate(R)]
    L = [(t, v) for t, row in enumerate(R) for v in row if t < v]
    m = len(set(sites.values()))
    assert 2 * m == n + 4 and len(set(T)) == n and all(len(t) == 3 for t in T)
    assert len(L) == len({T[i] & T[j] for i, j in L}) == 3 * n // 2
    assert all(len(T[i] & T[j]) == 2 for i, j in L)
    assert all(sum(x in tri for tri in T) >= 4 for x in range(m))
    return R, T, L


def replace(regular, e, k):
    R, T, L = regular
    i, j = L[e]
    n = len(T)
    m = n // 2 + 2
    x = one(T[i] & T[j] & T[R[i][R[i].index(j) - 1]])
    y = one((T[i] & T[j]) - {x})
    chain = [x] + list(range(m, m + k - 1)) + [y]
    columns = [(i, j)] + [(n + 2 * d, n + 2 * d + 1) for d in range(k - 1)]
    slots = [[T[t] & T[v] for v in adj] for t, adj in enumerate(R)]
    slots += [None] * (2 * k - 2)
    source = slots[i], slots[j]
    physical = list(T) + [None] * (2 * k - 2)
    for r, column in enumerate(columns):
        names = {x: chain[r], y: chain[r + 1]}
        for a, t in enumerate(column):
            slots[t] = [frozenset(names.get(v, v) for v in side) for side in source[a]]
            physical[t] = frozenset().union(*slots[t])
    owners = defaultdict(set)
    for t, row in enumerate(slots):
        for edge in row:
            owners[edge].add(t)
    assert all(len(pair) == 2 for pair in owners.values())
    flat = tuple(one(owners[edge] - {t}) for t, row in enumerate(slots) for edge in row)
    new = rotation(len(physical), flat)
    labels = {
        a: one(set.intersection(*(set(new[1][t]) for t, s in enumerate(physical) if a in s)))
        for a in range(m + k - 1)
    }
    assert len(set(labels.values())) == len(labels)
    assert [frozenset(labels[x] for x in tri) for tri in physical] == new[1]
    return new, columns, labels, chain


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1])


def plane(P, t):
    a, b, c = (P[v] for v in sorted(t))
    normal = cross(sub(b, a), sub(c, a))
    return normal, dot(normal, a)


def height(P, t, V):
    normal, d = plane(P, t)
    return Fr(d - normal[0] * V[0] - normal[1] * V[1], normal[2])


def flippable(P, T, L, f):
    status = {}
    for ind, (s, t) in enumerate(L):
        if f in (s, t):
            continue
        i, j = sorted(T[s] & T[t])
        k, l = sorted(T[s] ^ T[t])
        assert area(P[i], P[j], P[k]) * area(P[i], P[j], P[l]) < 0
        D = area(P[k], P[l], P[i]) * area(P[k], P[l], P[j])
        status[ind] = (D < 0) - (D > 0)
    return status


def drawing(z, weight, stats=None):
    T = z["T"]
    F = T[z["F"]]
    m = len(T) // 2 + 2
    adjacent = [set() for _ in range(m)]
    faces = defaultdict(list)
    for t in T:
        for x in t:
            adjacent[x].update(t - {x})
        if t != F:
            for x, y in combinations(t, 2):
                faces[vset(x, y)].append(t)
    rim = sorted(F)
    inside = sorted(set(range(m)) - F)
    xy = {rim[0]: (0, 0), rim[1]: (1, 0), rim[2]: (0, 1)}
    # Weighted averages with three fixed rim sites determine the drawing.
    rows = []
    for x in inside:
        row = [
            sum(weight(x, v) for v in adjacent[x])
            if y == x
            else -weight(x, y)
            if y in adjacent[x]
            else 0
            for y in inside
        ]
        row += [weight(x, y) if y in adjacent[x] else 0 for y in rim[1:]]
        rows.append(list(map(Fr, row)))
    determinant = 1
    for j, row in enumerate(rows):
        p = row[j]
        assert p > 0
        determinant *= p
        rows[j] = [x / p for x in row]
        for i in range(len(rows)):
            if i == j:
                continue
            c = rows[i][j]
            if c:
                rows[i] = [x - c * y for x, y in zip(rows[i], rows[j])]
    if stats is not None:
        stats["det"] = determinant
    xy.update({x: tuple(row[-2:]) for x, row in zip(inside, rows)})
    d = lcm(*(u.denominator for point in xy.values() for u in point))
    q = [tuple(int(v * d) for v in xy[x]) for x in range(m)]
    # Integrate the face planes across each weighted side. Their values
    # agree on the shared segment. Check consistency before rounding.
    start = next(t for t in T if t != F)
    heights = {start: (0, 0, 0)}
    todo = [start]
    while todo:
        t = todo.pop()
        for x, y in combinations(t, 2):
            side = vset(x, y)
            if side <= F:
                continue
            other = one([u for u in faces[side] if u != t])
            rotation = area(q[x], q[y], q[one(t - side)])
            assert rotation * area(q[x], q[y], q[one(other - side)]) < 0
            w = weight(x, y) * (1 if rotation > 0 else -1)
            a = (q[x][1] - q[y][1]) * w
            b = (q[y][0] - q[x][0]) * w
            phi = add(heights[t], (a, b, -a * q[x][0] - b * q[x][1]))
            if other in heights:
                assert phi == heights[other]
            else:
                heights[other] = phi
                todo.append(other)
    assert len(heights) == len(T) - 1
    alt = [one({dot(h, q[x] + (1,)) for t, h in heights.items() if x in t}) for x in range(m)]
    c = alt[rim[0]]
    a, b = [(alt[v] - c) // d for v in rim[1:]]
    h = [alt[x] - dot((a, b, c), q[x] + (1,)) for x in range(m)]
    assert min(h) == 0 and {x for x in range(m) if h[x] == 0} == F
    return [(Fr(x, d), Fr(y, d), Fr(v, max(h))) for (x, y), v in zip(q, h)]


def trim(A, N):
    return [tuple(round(x * N) for x in row) for row in A]


def word_data(z, w):
    T, L, F = z["T"], z["L"], z["F"]
    used = [set() for _ in T]
    for t, u in L:
        x, y = sorted(T[t] & T[u])
        if (w >> x ^ w >> y) & 1:
            used[t].add(u)
            used[u].add(t)
    assert all(len(r) in (0, 2) for r in used)
    holes = {i for i, row in enumerate(used) if not row}
    if F in holes:
        return -1, holes
    return z["R"][F].index(one(set(z["R"][F]) - used[F])), holes


def old_cap(z, r, n, old):
    """Extend a ray from the tip midpoint beyond the far endpoint.
    Split the remaining edge once more. The verifier checks all new support signs.
    """
    columns = z["columns"]
    pos, which = one(
        (s, t) for s, col in enumerate(columns) for t, v in enumerate(col) if v == z["F"]
    )
    assert pos in (0, 2)
    opening = columns[0][which]
    other = columns[0][1 - which]
    S = z["original"][1]
    u, v = z["chain"][0], z["chain"][-1]
    if pos == 2:
        u, v = v, u
    a, b = (one(S[t] - {u, v}) for t in (opening, other))
    A = old[r, n, opening]
    P = [(2048 * x - h, 2048 * y, h) for x, y, h in A]
    q = tuple(round(Fr(6 * P[v][i] - P[a][i] - P[b][i], 4)) for i in range(2))
    low = height(P, S[other], q)
    high = min(height(P, t, q) for j, t in enumerate(S) if j != other)
    assert low < high
    first = q + (int((low + high) / 2),)
    X = len(P)
    Q = P + [first]
    q2 = ((q[0] + P[v][0]) // 2 + 1, (q[1] + P[v][1]) // 2)
    low = max(height(Q, t, q2) for t in (vset(v, a, X), vset(v, b, X), vset(u, a, X)))
    high = min(
        height(Q, t, q2)
        for t in [vset(u, b, X)] + [t for j, t in enumerate(S) if j not in (opening, other)]
    )
    assert low < high
    second = q2 + (int((low + high) / 2),)
    P.extend([first, second] if pos == 0 else [second, first])
    result = [None] * len(P)
    for i, j in z["labels"].items():
        x, y, h = P[i]
        result[j] = (x + h, y, h)
    return result


def new_cap(z, N, M):
    """Place the designated endpoint on the line through its two tips.
    The drawing and rounding steps find integer data. The checker tests them directly.
    """
    T, L, F = z["T"], z["L"], z["F"]
    i, j = L[one(z["C"])]
    ends = T[i] & T[j]
    tips = T[i] ^ T[j]
    x = min(ends - T[F], key=lambda v: (sum(v in t for t in T), v))
    a, b = sorted(tips)

    def draw(ratio):
        def weight(u, v):
            u, v = sorted((u, v))
            w = 7 + (57 * u + 43 * v + 19 * u * v + 45) % 37
            if x not in (u, v) or {u, v} <= ends | tips:
                w *= 32
            return w * (ratio.numerator if {u, v} == ends else ratio.denominator)

        stats = {}
        pos = drawing(z, weight, stats)
        return pos, area(pos[a], pos[b], pos[x]) * stats["det"]

    # Before clearing a common denominator in the weights, vary only the
    # chosen conductance. Use linear interpolation of determinant times
    # signed area to propose a zero, then check the alignment exactly.
    _, f0 = draw(0)
    _, f1 = draw(1)
    assert f0 * f1 < 0
    A, check = draw(f0 / (f0 - f1))
    assert not check
    axis = max(range(2), key=lambda j: abs(A[b][j] - A[a][j]))
    t = (A[x][axis] - A[a][axis]) / (A[b][axis] - A[a][axis])
    m = round(M * t)
    assert 0 < m < M
    P = trim(A, N)
    for v in [a, b]:
        P[v] = tuple(M * round(Z * N / M) for Z in A[v][:2]) + (P[v][2],)
    P[x] = tuple(((M - m) * P[a][j] + m * P[b][j]) // M for j in range(2)) + (P[x][2],)
    if P[a][1] == P[b][1]:
        P = [(y0, x0, h0) for x0, y0, h0 in P]
    return P


def main(directory):
    original = {(r, n): rotation(n, flat) for r, n, *flat in rows(directory / "catalogue.txt")}
    old = {
        (row["label"], row["n"], row["F"]): row["cap"]
        for row in json.loads((directory / "singular.json").read_text())
    }
    singles = {row[:4]: row[4:] for row in rows(directory / "templates.txt")}
    pairs = {row[:5]: row[7:] for row in rows(directory / "interior.txt") if row[5:7] == (-1, 2)}
    cert = []
    for r, n, e, F, N, M in DESIGNS:
        key = (r, n, e, 3, F)
        (R, T, L), cols, labels, chain = replace(original[r, n], e, 3)
        z = {
            "F": F,
            "R": R,
            "T": T,
            "L": L,
            "columns": cols,
            "labels": labels,
            "chain": chain,
            "original": original[r, n],
        }
        words = [(word, *word_data(z, word)) for word in singles[key[:4]]]
        holes = [set().union(*(h for w, t, h in words if t == turn)) for turn in range(3)]
        C = z["C"] = [
            j
            for j, (u, v) in enumerate(L)
            if F not in (u, v) and all({u, v} & pool for pool in holes)
        ]
        P = new_cap(z, N, M) if N else old_cap(z, r, n, old)
        free = flippable(P, T, L, F)
        candidate = one(j for j in C if free[j] == 0)
        i, j = L[candidate]
        a, b = sorted(T[i] ^ T[j])
        x = one(t for t in T[i] & T[j] if not area(P[a], P[b], P[t]))
        if flippable([(32768 * u - h, v, h) for u, v, h in P], T, L, F)[candidate] != -1:
            P = [(-u, v, h) for u, v, h in P]
        sat = [0, 0, 0]
        for w, turn, missing in words:
            if turn >= 0 and set(L[candidate]) & missing:
                sat[turn] = w
                if all(sat):
                    break
        assert all(sat)
        raw = pairs[key]
        options = [
            raw[j : j + 5]
            for j in range(0, len(raw), 5)
            if free[raw[j]] == 1 and free[raw[j + 1]] == 1
        ]

        def distinct(row, T=T, L=L, candidate=candidate):
            A, B = [set().union(*(T[h] for h in L[index])) for index in row[:2]]
            E = set().union(*(T[h] for h in L[candidate]))
            return len(A & B) + len(A & E) + len(B & E)

        first = min(options, key=distinct)

        def ends(index, L=L, T=T):
            s, t = L[index]
            return sorted(T[s] & T[t])

        cert.append(
            {
                "key": key,
                "cap": P,
                "candidates": sorted(ends(v) for v in C),
                "aligned": [a, x, b],
                "free": ends(candidate),
                "one": sat,
                "two": first,
            }
        )
    print("[\n" + ",\n".join(json.dumps(row, separators=(",", ":")) for row in cert) + "\n]")


if __name__ == "__main__":
    assert len(sys.argv) == 2
    main(Path(sys.argv[1]))
