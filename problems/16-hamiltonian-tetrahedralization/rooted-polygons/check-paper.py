"""Compare the printed data to both replays, then test two independent checks.

Requires Python 3.10 or newer. Run python3 -B check-paper.py.
The direct Hamiltonian search uses no matching census. The last test exercises
the nonspanning construction where the complementary disk has an interior site.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import re
import runpy

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

here = Path(__file__).resolve().parent
text = (here.parent / "blocked-triangles.tex").read_text()
sp = runpy.run_path(str(here / "spanning.py"))
small = runpy.run_path(str(here / "icosahedron.py"))
numbers = lambda s: list(map(int, re.findall(r"-?\d+", s)))


def between(a, b, source=text):
    assert source.count(a) == 1
    tail = source.split(a)[1]
    assert b in tail
    return tail.split(b)[0]


def rows(label):
    s = between(r"\label{" + label + "}", r"\bottomrule")
    return s.split(r"\midrule")[1].strip().splitlines()


triangles = {}
for line in rows("input"):
    data = numbers(line)
    assert len(data) == 16
    for k in range(0, 16, 4):
        i, a, b, c = data[k:k + 4]
        assert i not in triangles
        triangles[i] = frozenset((a, b, c))
assert [triangles[i] for i in range(44)] == sp["T"]
assert numbers(between(r"\label{chosen}", r"\end{equation}")) == sp["order"]
cycles = {}
for line in rows("orders"):
    if "&" not in line:
        continue
    a, b = line.split("&")
    if a.strip():
        key = int(a)
        cycles[key] = []
    cycles[key].extend(numbers(b))
assert cycles == sp["CYCLES"]
assert numbers(between("For instance the cycle", "misses the adjacent pair")) == sp["row_cycle"]
for letter in ("X", "Y", "U"):
    assert set(numbers(between(letter + (r"&=\{" if letter != "U" else r"=\{"), r"\}"))) == sp[letter]
xs = re.findall(r"\nx&([^\n]+)\ny&([^\n]+)\nz&([^\n]+)", text)
assert len(xs) == 1
assert list(zip(*(numbers(s) for s in xs[0]))) == small["icosahedron_raw"]
oct_input = between(r"\label{oct}", r"\end{equation}")
assert numbers(oct_input) == [20, 2, 10, -6, 40, 4, 20, 2, 10, -6, 40, 4]
oct_table = between(r"$(i,j,k)$&free sides", r"\bottomrule")
oct_cases = []
for line in oct_table.splitlines()[1:]:
    params, free, *stats = line.split("&")
    triple = tuple(numbers(params))
    oct_cases.append(triple)
    named = {frozenset(s) for s in re.findall(r"[ABCxyz]{2}", free)}
    assert small["octahedra"][triple] == (named, tuple(numbers(" ".join(stats))))
assert oct_cases == [(1, 1, 1), (0, 1, 1), (0, 0, 1), (0, 0, 0), (0, -1, -1)]
for line in between(r"u&N(u)\cap X&N(u)\cap Y\\\midrule", r"\end{array}").strip().splitlines():
    u, x, y = line.split("&")
    for tree, values in zip("XY", (x, y)):
        path = numbers(values)
        assert set(path) == sp["tree_neighbors"][int(u), tree]
        assert all(tuple(sorted(e)) in sp["E"] for e in zip(path, path[1:]))
replacement = between(r"\label{replace}", r"\end{equation}").replace("p", "24")
cells = [frozenset(numbers(s)) for s in re.findall(r"\(([^)]+)\)", replacement)]
assert len(cells) == 3 and set(cells) <= sp["common_meshes"][0]
assert 24 not in cells[1] and 24 in cells[0] & cells[2]
census = numbers(between(r"\text{matchings}&", r"\end{array}"))
assert census == [sp["counts"].get(i, 0) for i in range(1, 7)]
assert sum(census) == 939
exchange_data = runpy.run_path(str(here / "check-exchanges.py"))
exchange_counts, _ = exchange_data["matching_counts"](sp)
printed_counts = {}
for line in rows("counts-table"):
    data = numbers(line)
    assert len(data) == 15
    for i in range(0, 15, 5):
        a, b, *triple = data[i:i+5]
        assert (a, b) not in printed_counts
        printed_counts[a, b] = tuple(triple)
assert printed_counts == exchange_counts
assert sum(all(t) for t in printed_counts.values()) == 16
assert sum(sum(c > 0 for c in t) == 2 for t in printed_counts.values()) == 3
assert sum(not any(t) for t in printed_counts.values()) == 2
print("All 63 printed post-exchange counts match the perfect-matching census.")
assert not re.findall(r"\\(?:input|include|includegraphics|bibliography)\{", text)
refs = re.findall(r"\\bibitem\{(.*?)\}", text)
cites = [item for s in re.findall(r"\\cite(?:\[[^]]+\])?\{(.+?)\}", text)
         for item in s.split(",")]
assert len(refs) == len(set(refs)) and set(cites) == set(refs)
print("Printed input, insertion order, trees, cycles, examples and citations agree.")


# Independent path search. The initial and final vertices are neighbors of F.
adj = [sum(1 << j for j in triangles if len(triangles[i] & triangles[j]) == 2)
       for i in range(44)]
start = 7


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


@lru_cache(None)
def path(u, v, unused):
    if not unused:
        return int(bool(adj[u] & (1 << v)))
    choices = adj[u] & unused
    if not choices or not (adj[v] & unused):
        return 0
    active = unused | (1 << u) | (1 << v)
    for w in bits(unused):
        links = adj[w] & active
        if links.bit_count() < 2:
            return 0
        if links.bit_count() == 2 and links & (1 << u):
            choices &= 1 << w
            if not choices:
                return 0
    return sum(path(w, v, unused ^ (1 << w)) for w in bits(choices))


table = between(r"\label{contactcounts}", r"\end{equation}")
fields = numbers(between("(u,v)&", r"\\\midrule", table))
endpoints = list(zip(fields[::2], fields[1::2]))
expected = numbers(between("h(u,v,S)&", r"\end{array}", table))
assert endpoints == [(2, 1), (8, 0), (13, 0), *combinations(bits(adj[start]), 2)]
assert expected == [16, 16, 16, 0, 0, 0]
for (u, v), count in zip(endpoints, expected):
    unused = ((1 << 44) - 1) ^ (1 << start) ^ (1 << u) ^ (1 << v)
    assert path(u, v, unused) == count
    if count:
        order = [u]
        while unused:
            w = next(w for w in bits(adj[order[-1]] & unused)
                     if path(w, v, unused ^ (1 << w)))
            order.append(w)
            unused ^= 1 << w
        order.append(v)
        assert len(order) == 43 and set(order) == set(range(44)) - {start}
        assert all(b in sp["G"][a] for a, b in zip(order, order[1:]))
print("Direct path counts confirm every single contact and exclude every pair:", expected)


# A nonspanning polygon of the type in Figure 1. The single interior site
# of D is w=8, at the average of its neighbors 3,4,5,6,7 in the limit.
q = [(0, 0), (20, 0), (10, 20), (5, 0), (10, 0), (15, 0), (5, 10), (15, 10), (10, 4)]
assert all(sum(q[i][k] for i in range(3, 8)) == 5 * q[8][k] for k in (0, 1))
patch = [(0, 1, 2), (0, 1, 4), (0, 3, 4), (1, 4, 5), (0, 2, 6), (1, 2, 7)]
disk = [(0, 3, 6), (3, 8, 6), (3, 4, 8), (4, 5, 8), (5, 7, 8),
        (5, 1, 7), (6, 8, 7), (6, 7, 2)]
orient = sp["area"]
assert all(orient(*(q[i] for i in f)) > 0 for f in disk)
# Store each affine plane by evaluating it at every limiting point.
planes = {disk[0]: [0] * len(q)}
queue = [disk[0]]
for f in queue:
    for g in disk:
        shared = set(f) & set(g)
        if len(shared) != 2:
            continue
        a, b = shared
        if f[(f.index(a) + 1) % 3] != b:
            a, b = b, a
        candidate = [z + orient(q[a], q[b], t) for z, t in zip(planes[f], q)]
        if g in planes:
            assert planes[g] == candidate
        else:
            planes[g] = candidate
            queue.append(g)
heights = [min(vals) for vals in zip(*planes.values())]
assert len(planes) == len(disk)
for f, plane in planes.items():
    assert all((plane[i] == heights[i]) == (i in f) for i in range(len(q)))
z = [40 * h - ((40 - 2 * x - y) * heights[0] + (2 * x - y) * heights[1]
                + 2 * y * heights[2]) for h, (x, y) in zip(heights, q)]
assert z[:3] == [0, 0, 0] and min(z[3:]) > 0
R = 4096
m = R ** 2
positions = [[m * x, m * y] for x, y in q]
for i, corner, scale in [(4, 2, 1), (6, 1, 1), (7, 0, 1), (3, 2, R), (5, 2, R)]:
    positions[i] = [(m - scale) * s + scale * t for s, t in zip(q[i], q[corner])]
lift = [(*q0, h, 1) for q0, h in zip(positions, z)]
for f in patch + disk:
    signs = [sp["orient"](lift, f, i) for i in range(len(q)) if i not in f]
    assert min(signs) > 0 or max(signs) < 0
for a, b in set.union(*(sp["edges"](f) for f in patch)) - sp["edges"](patch[0]):
    i, j = [next(k for k in f if k not in (a, b)) for f in patch + disk if a in f and b in f]
    assert (orient(positions[i], positions[j], positions[a]) *
            orient(positions[i], positions[j], positions[b])) > 0
assert {v for t in patch for v in t} == set(range(8))
sides = set.union(*(sp["edges"](f) for f in patch + disk))
assert min(sum(i in e for e in sides) for i in range(len(q))) == 4
for branch in (patch[1:4], patch[4:5], patch[5:6]):
    sites = set().union(*branch)
    assert {e for e in sides if set(e) <= sites} == set.union(*(sp["edges"](f) for f in branch))

# Independently verify the projective image by exact rational arithmetic.
faces = set(map(frozenset, patch + disk))
rim = frozenset(patch[0])
raw = [(*pt, h) for pt, h in zip(positions, z)]
_, free = small["verify"](raw, max(z) + 1, faces, rim)
assert not any(sp["edges"](f) & free for f in patch)
print("Interior-site lift, projected supports and strict blockages checked on Figure 1.")


# A strictly blocked edge and an aligned edge give different products. These coordinates
# exercise both on a separate six-site projection. In the first case even the
# negative product of the two tip signs does not make the side free.
regression = [(0, -20, 0), (20, 0, 0), (-10, 20, 0), (-1, 4, 17), (0, 0, 18), (10, 0, 10)]
angles = small["area"]
assert [angles(regression, 1, 5, j) for j in (0, 3)] == [200, -40]
assert [angles(regression, 0, 3, j) for j in (1, 5)] == [-500, -260]
assert angles(regression, 1, 4, 5) == 0


# Verify fresh outputs of the general construction, independently of its
# harmonic and lifting calculations. Scale to integers for testing signs.
realize = runpy.run_path(str(here / "realize.py"))["realize"]


def check_realization(faces, order):
    from math import lcm

    result = realize(faces, order)
    rim_index = order[0]
    n = len(result.vertices)
    sites = set(range(n))
    planar_scale = lcm(*(t.denominator for pt in result.projected for t in pt))
    pos = [tuple(int(t*planar_scale) for t in pt) for pt in result.projected]
    assert all(orient(pos[a], pos[b], pos[c]) for a, b, c in combinations(sites, 3))
    homogeneous = []
    for point in (*result.vertices, result.apex):
        denominator = lcm(*(t.denominator for t in point))
        homogeneous.append((*[int(t*denominator) for t in point], denominator))
    m = -result.apex[2]
    assert m > max(result.heights)
    for (a, b, z), projected in zip(result.vertices, result.projected):
        assert (m*a/(z+m), m*b/(z+m)) == projected
    for i, face in enumerate(faces):
        signs = [sp["orient"](homogeneous, face, j) for j in sites - set(face)]
        assert min(signs) > 0 or max(signs) < 0
        sign = signs[0] * sp["orient"](homogeneous, face, n)
        assert sign != 0 and (sign < 0) == (i == rim_index)
    sides = set.union(*(sp["edges"](t) for t in faces))
    target = set.union(*(sp["edges"](faces[i]) for i in order))
    actual = sp["edges"](faces[rim_index])
    for a, b in sides - actual:
        c, d = [next(v for v in t if v not in (a, b)) for t in faces if a in t and b in t]
        assert orient(pos[a], pos[b], pos[c]) * orient(pos[a], pos[b], pos[d]) < 0
        if orient(pos[c], pos[d], pos[a]) * orient(pos[c], pos[d], pos[b]) > 0:
            actual.add((a, b))
    assert target <= actual
    if len(order) == n-2 and min(sum(i in e for e in sides) for i in sites) >= 4:
        assert actual == target
    return result


tetrahedron = list(combinations(range(4), 3))
check_realization(tetrahedron, [0])
check_realization(tetrahedron, [0, 1])
drawing = check_realization(patch + disk, list(range(len(patch))))
assert [(20*x + 10*y, 20*y) for x, y in drawing.limit] == q
oct_faces = [(0, 1, 2), (0, 1, 3), (1, 3, 4), (3, 4, 5),
             (0, 2, 5), (0, 3, 5), (1, 2, 4), (2, 4, 5)]
try:
    realize(oct_faces, [0, 1, 2, 3])
except ValueError as exc:
    assert "not induced" in str(exc)
else:
    raise AssertionError("Accepted a branch missing Az.")
for length in range(1, len(sp["order"]) + 1):
    fresh = check_realization(sp["T"], sp["order"][:length])
assert all((x * sp["D"], y * sp["D"]) == sp["q"][i] for i, (x, y) in enumerate(fresh.limit))
print("General rational constructor verified on the tetrahedron, Figure 1 and all 22 "
      "catalogue prefixes. The noninduced octahedral branch was rejected.")
