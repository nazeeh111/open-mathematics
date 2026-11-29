"""Exact fourth-power test for the row-swap subgroup. Python 3 standard library."""

from collections import deque
import sys


def matmul(a, b):
    rows = (0, b & 3, b >> 2, (b & 3) ^ (b >> 2))
    return rows[a & 3] | (rows[a >> 2] << 2)


full = "--gl2" in sys.argv
matrices = [9, 6, 7, 11, 13, 14] if full else [9, 6]
m = len(matrices)


def mul(x, y):
    a, h = divmod(x, m)
    b, k = divmod(y, m)
    return (a ^ matmul(matrices[h], b)) * m + matrices.index(
        matmul(matrices[h], matrices[k])
    )


P = range(16 * m)
gens = (9 * m, 1, 3) if full else (m, 2 * m, 1)
edges = [(x, j) for x in P for j in range(3)]
path = {0: []}
tree = set()
queue = deque([0])
while queue:
    x = queue.popleft()
    for j, s in enumerate(gens):
        y = mul(x, s)
        if y not in path:
            edge = (x, j)
            tree.add(edge)
            path[y] = path[x] + [(edge, 1)]
            queue.append(y)
assert len(path) == len(P)
chords = [edge for edge in edges if edge not in tree]
index = {edge: i for i, edge in enumerate(chords)}
cycles = []
for edge in chords:
    x, j = edge
    y = mul(x, gens[j])
    cycles.append(path[x] + [(edge, 1)] + [(e, -s) for e, s in path[y]])


# A vector over Z/4 is two bit planes (low, high).
def add(v, w):
    a, b = v
    c, d = w
    return a ^ c, b ^ d ^ (a & c)


def scale(v, k):
    a, b = v
    return (a if k & 1 else 0, (b if k & 1 else 0) ^ (a if k & 2 else 0))


def translated(u, walk):
    result = (0, 0)
    for (x, j), sign in walk:
        bit_index = index.get((mul(u, x), j))
        if bit_index is not None:
            bit = 1 << bit_index
            result = add(result, (bit, bit if sign < 0 else 0))
    return result


def norm(u, g, walk):
    result = (0, 0)
    for _ in range(4):
        result = add(result, translated(u, walk))
        u = mul(u, g)
    return result


def invertible_base(g):
    a, h = divmod(g, m)
    r, s = a >> 2, a & 3
    return not h and r and s and r != s


def relations():
    for g in P:
        if invertible_base(g) or mul(mul(g, g), mul(g, g)) != 0:
            continue
        for u in P:
            yield norm(u, g, path[g])
        # All conjugates of g are bad, so the norms already form an
        # invariant family as g varies and cycles spans the whole module.
        for cycle in cycles:
            yield norm(0, g, cycle)


units = []


def project(v):
    for bit, row in units:
        k = int(bool(v[0] & bit)) + 2 * int(bool(v[1] & bit))
        v = add(v, scale(row, -k))
    return v


torsion = []
for row in relations():
    row = project(row)
    if row[0]:
        bit = row[0] & -row[0]
        if row[1] & bit:
            row = scale(row, 3)
        units.append((bit, row))
    else:
        torsion.append(row)

binary = {}


def reduce_binary(a):
    while a and a.bit_length() in binary:
        a ^= binary[a.bit_length()]
    return a


for row in torsion:
    lo, hi = project(row)
    assert lo == 0
    rem = reduce_binary(hi)
    if rem:
        binary[rem.bit_length()] = rem


def survives(v):
    lo, hi = project(v)
    return bool(lo or reduce_binary(hi))


assert all(not survives(v) for v in relations())
print(
    f"vertices={len(P)} chords={len(chords)} unit_pivots={len(units)} even_pivots={len(binary)}"
)
for g in P:
    if invertible_base(g):
        basic = survives(norm(0, g, path[g]))
        variable = sum(survives(norm(0, g, c)) for c in cycles)
        print(
            f"base_bits={g // m:04b} fourth_power_survives={basic} surviving_norm_columns={variable}"
        )
