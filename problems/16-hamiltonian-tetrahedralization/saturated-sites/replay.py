"""Exact checks for the examples of saturated.tex. Run with Python 3.10+."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations as comb
from math import prod

from completion import completion

if not __debug__:
    raise RuntimeError("Run without -O. Verification uses assertions.")


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]))


def key(vertices):
    return ''.join(sorted(vertices))


def words(s):
    return [key(w) for w in s.split()]


def components(sites, edges):
    label = {i: i for i in sites}
    for a, b in edges:
        x, y = label[a], label[b]
        label = {i: (y if j == x else j) for i, j in label.items()}
    return len(set(label.values()))


def mono(colors, t):
    return len({colors[int(v)] for v in t}) == 1


def check_stress(sites, pts, locked, free, prism):
    # Eliminate the locked columns of the equilibrium matrix. Its
    # transpose on those columns is the pinned rigidity matrix, up to sign.
    interior = sites[3:]
    rim = set(words("01 12 02"))
    arrows = sorted(locked - rim)
    edges = arrows + sorted(free)
    n = len(arrows)
    assert n == 2 * len(interior)

    def coefficient(i, j, e):
        if i not in e:
            return Fraction(0)
        u, = set(e) - {i}
        delta = pts[u][j] - pts[i][j]
        return Fraction(delta if e in locked else -delta)

    rows = [[coefficient(i, j, e) for e in edges] for i in interior for j in range(2)]
    rank = 0
    for col in range(n):
        pivot = next((i for i in range(rank, n) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][col]
        rows[rank] = [x/scale for x in rows[rank]]
        for i in range(n):
            if i != rank:
                factor = rows[i][col]
                rows[i] = [a - factor*b for a, b in zip(rows[i], rows[rank])]
        rank += 1

    if not prism:
        # The unique extension of each nonnegative coordinate vector is
        # nonnegative. Their sum is positive on every arrow.
        assert rank == n
        assert all(min(r[n:]) >= 0 and max(r[n:]) > 0 for r in rows)
    else:
        assert rank == n-1
        assert not any(rows[-1][:n])
        assert min(rows[-1][n:]) > 0 or max(rows[-1][n:]) < 0
        speed = dict(zip(sites, [(0, 0)]*3 + [(1, -1), (1, 2), (-2, -1)]))
        for e in edges:
            a, b = e
            change = sum((speed[a][i]-speed[b][i])*(pts[a][i]-pts[b][i])
                         for i in range(2))
            assert change == (0 if e in locked else -9)
        for v in interior:
            for i in range(2):
                assert sum((3 if u in "012" else 2)*(pts[u][i]-pts[v][i])
                           for u in sites if key((v, u)) in locked) == 0
    return rank


def check_example(name, xy, heights, faces, support, parents, colors, initial,
                  changes, answer, extra="", *, prism=False, straight=False):
    sites = ''.join(map(str, range(len(xy))))
    vertices = sites + "p"
    pts = {i: (*xy[int(i)], 1, heights[int(i)]) for i in sites}
    pts["p"] = (0, 0, 0, 1)
    assert all(p[3] > 0 for p in pts.values())
    plane = Fraction(1, 1 + max(heights))
    for i in sites:
        u, v, _, h = pts[i]
        assert 0 < plane < Fraction(1, h)
        assert tuple(Fraction(t, h) * (plane*h) / plane for t in (u, v)) == (u, v)

    @cache
    def side(f, x):
        return det([pts[j] for j in (*f, x)])

    def orient(a, b, c):
        return det([pts[j][:3] for j in (a, b, c)])

    def facets(vs):
        out = set()
        for t in comb(vs, 3):
            s = [side(t, x) for x in vs]
            if min(s) == 0 or max(s) == 0:
                out.add(key(x for x, d in zip(vs, s) if not d))
        return out

    def volume6(t):
        return Fraction(abs(side(t[:3], t[3])), prod(pts[i][3] for i in t))

    @cache
    def separated(a, b):
        # At an intersection every vertex exclusive to either simplex must
        # have barycentric coefficient zero. A weakly separating plane
        # certifies this for every exclusive vertex strictly off that plane.
        common = set(a) & set(b)
        exclusive = set(a) ^ set(b)
        for f in comb(sorted(set(a) | set(b)), 3):
            if not common.issubset(f):
                continue
            signs = [side(f, x) for x in a] + [-side(f, x) for x in b]
            if min(signs) >= 0 or max(signs) <= 0:
                exclusive = {x for x in exclusive if not side(f, x)}
        return not exclusive

    collinear = {key(t) for t in comb(sites, 3) if not orient(*t)}
    assert collinear == ({"036"} if straight else set())
    far = words(faces)
    hull = set(words(support))
    rim = set(words("01 02 12"))
    marks = set(words("p01 p12 p02"))
    assert facets(sites) == hull | {"012"}
    assert facets(vertices) == hull | marks
    assert all(sum(x in t for t in hull | marks) >= 3 for x in vertices)
    assert all(sum(set(f) <= set(h) for h in hull) == 1 for f in far)
    assert all(sum(set(f) <= set(h) for f in far) == len(h)-2 for h in hull)
    assert all(side("012", "p") * side("012", i) < 0 for i in sites[3:])
    assert all(side(t, "p") and all(side(t, "p")*side(t, i) >= 0 for i in sites)
               for t in far)
    if not prism:
        flat_sets = {key(t) for t in comb(vertices, 4) if not volume6(t)}
        assert flat_sets == ({"036p"} if straight else set())
        assert all(pts[i][3] == 1 + sum(z*z for z in pts[i][:2]) for i in sites)
    else:
        assert sum(len(h) == 4 for h in hull) == 3

    # The far triangles cover the rim once in projection. Check crossings,
    # opposite tips, orientations, parent pairs and all the local hull tests.
    assert all(orient(a, b, i) > 0 for i in sites[3:] for a, b in ("01", "12", "20"))
    assert sum(abs(orient(*t)) for t in far) == orient("0", "1", "2")
    triangles = ["012", *far]
    edges = sorted({key(e) for t in triangles for e in comb(t, 2)})
    for (a, b), (x, y) in comb(edges, 2):
        if len({a, b, x, y}) == 4:
            assert (orient(a, b, x)*orient(a, b, y) > 0
                    or orient(x, y, a)*orient(x, y, b) > 0)
    locked = set(rim)
    free, straight_edges = set(), set()
    tips = {i: [] for i in sites[3:]}
    for e in edges:
        x, y = [next(iter(set(f)-set(e))) for f in triangles if set(e) <= set(f)]
        if e in rim:
            continue
        a, b = e
        assert orient(a, b, x)*orient(a, b, y) < 0
        da, db = orient(x, y, a), orient(x, y, b)
        if da*db < 0:
            free.add(e)
        else:
            locked.add(e)
            if da*db == 0:
                straight_edges.add(e)
            else:
                u, v = (a, b) if abs(da) < abs(db) else (b, a)
                tips[u].append(v)
    assert [key(tips[i]) for i in sites[3:]] == words(parents)
    full = {v for v, rays in tips.items()
            if len(rays) != 2 or sum(v in e for e in edges) < 4}
    assert straight_edges == ({"23"} if straight else set())
    assert full == ({"3", "4"} if straight else set())
    if not straight:
        assert len(free) == len(sites)-3
    for v, rays in tips.items():
        if v in full:
            continue
        a, b = rays
        assert key((v, a, b)) in far
        for e in edges:
            if v not in e:
                continue
            u, = set(e)-{v}
            if u in (a, b):
                continue
            assert all(orient(a, b, u)*s > 0 for s in
                       (orient(a, b, v), orient(b, u, v), orient(u, a, v)))

    rank = None if straight else check_stress(sites, pts, locked, free, prism)
    locked.update(e for e in edges if set(e) & full)
    free.difference_update(locked)
    retained = locked | set(words(extra))
    assert retained <= set(edges)
    assert colors[:3] == "RBR"
    assert components(sites, [e for e in edges if mono(colors, e)]) == 2
    mono_h = [e for e in retained if mono(colors, e)]
    assert components(sites, mono_h) == len(sites)-len(mono_h)
    sources = {v for v in sites[3:] if sum(v in e for e in locked) == 2}
    assert all(any(v in e for e in retained-locked) for v in sources)
    omissions = {f for f in far if mono(colors, f)}
    opposite = {v for v in sources if any(v in e and not mono(colors, e) for e in edges)}

    def solve(palette, switches=False):
        result = completion(far, locked, {i: int(palette[int(i)] == 'B') for i in sites},
                            allow_switches=switches)
        if result is not None:
            cost, flips, additions = result
            return cost, flips, set(map(key, additions))

    result = solve(colors)
    assert result[:2] == ((len(omissions), len(words(extra))), set())
    if len(sites) == 7:
        assert result[2] in ({"14"}, {"46"})
    elif straight:
        assert sources == opposite == {"8"}
        assert free == set(words("56 58 68"))
        assert omissions == {"568"} and result[2] in ({"68"}, {"58"})
    else:
        assert result[2] == set(words(extra))
    if straight:
        assert set(mono_h) == set(words("02 04 47 36 15 68"))
    elif prism:
        assert not sources and free == set(words("05 13 24"))
        gap = "RBRRRB"
        h, k = words("01 12 14 45 35"), words("01 02 03 34 25")
        assert Counter(h+k) == Counter(locked) + Counter(["01"])
        assert components(sites, h) == components(sites, k) == 1
        assert all(not mono(gap, e) for e in h)
        assert components(sites, [e for e in edges if mono(gap, e)]) == 3
        assert all(not mono(gap, f) for f in triangles)
        assert solve(gap) is None and solve(gap, True) is None
        assert {e for e in edges if not mono(gap, e)} == set(words("01 13 14 12 05 35 45 25"))
    elif len(sites) == 8:
        assert sources == opposite == set("45")
        assert free == set(words("25 36 45 47 67"))
        assert set(mono_h) == set(words("02 05 13 16 37 46"))
        assert omissions == set(words("025 136 367 467"))
        direct = {t for t in omissions if any(
            set(e) <= set(t) and any(set(e) <= set(g) for g in set(far)-omissions)
            for e in free)}
        assert omissions-direct == {"136", "367"}
        # A diagonal from a different triangulation cannot be kept.
        assert "27" not in edges
        try:
            completion(far, locked | {"27"}, {i: int(colors[int(i)] == 'B') for i in sites})
        except ValueError as error:
            assert "only sides" in str(error)
        else:
            raise AssertionError("Accepted a face outside the given triangulation.")
        # All orientations agree in the redrawing used for the first run.
        drawing = [(0, 0), (655, 0), (0, 660), (339, 56),
                   (153, 351), (130, 216), (292, 286), (220, 114)]
        for t in comb(sites, 3):
            assert orient(*t) * det([(*drawing[int(i)], 1) for i in t]) > 0
    elif len(sites) == 7:
        assert sources == {"4"} and free == set(words("14 15 35 46"))
        assert not omissions
        blocked = "RBRBBBB"
        mono_s = {e for e in locked if mono(blocked, e)}
        assert mono_s == set(words("02 16 36 34 45"))
        assert components(sites, mono_s) == len(sites)-len(mono_s) == 2
        assert all(mono(blocked, e) for e in edges if "4" in e)
        assert solve(blocked) is None and solve(blocked, True) is None
        assert all(components(sites, mono_s | {e}) == 2 for e in ("14", "46"))
    else:
        assert sources == set("58") and opposite == {"5"}
        assert free == set(words("34 45 47 56 58 68"))
        assert omissions == set(words("458 478 568 678"))
        assert set(mono_h) == set(words("02 23 14 67 48 78 58"))
        changed = "RBRBBBBBB"
        assert components(sites, [e for e in edges if mono(changed, e)]) == 2
        assert components(sites, [e for e in locked if mono(changed, e)]) == 2
        assert solve(changed) is None
        assert solve(changed, True)[1:] == ({"5"}, {"58"})

    target = sum(volume6(t+"p") for t in far)
    boundary = set(far)
    covered = words(initial)
    remaining = {key("p"+t) for t in omissions}
    assert set(covered) == {key("p"+f) for f in set(far)-omissions}
    # Check the complete cut, including the two end sides. Adjacency alone
    # does not ensure that a traversal comes from the displayed coloring.
    route = ["01", *(key((set(a) & set(b)) - {"p"})
                     for a, b in zip(covered, covered[1:])), "12"]
    assert Counter(route) == Counter(e for e in edges if not mono(colors, e))

    def audit():
        mesh = sorted([*covered, *remaining])
        assert len(set(mesh)) == len(mesh)
        assert all(len(t) == len(set(t)) == 4 and volume6(t) > 0 for t in mesh)
        assert sum(map(volume6, mesh)) == target
        assert all(separated(a, b) for a, b in comb(mesh, 2))
        incidence = Counter(key(f) for t in mesh for f in comb(t, 3))
        assert all(v in (1, 2) for v in incidence.values())
        assert {f for f, v in incidence.items() if v == 1} == boundary | marks
        assert all(sum(set(f) <= set(h) for h in hull) == 1 for f in boundary)
        assert all(incidence[key("p"+e)] == 2 for e in retained - rim)
        for f, count in incidence.items():
            if count == 2:
                x, y = [next(iter(set(t)-set(f))) for t in mesh if set(f) <= set(t)]
                assert side(f, x)*side(f, y) < 0
        assert all(len(set(a) & set(b)) == 3 for a, b in zip(covered, covered[1:]))
        assert set("p01") <= set(covered[0]) and set("p12") <= set(covered[-1])
        return sum(v == 2 for v in incidence.values())

    audit()
    moves = Counter()
    for row in changes:
        wall, owner, incoming, *new = row.split()
        owner, incoming = key(owner), key(incoming)
        shared = set(owner) & set(incoming)
        assert shared == set("p"+wall) and wall in free-retained
        tips = set(owner) ^ set(incoming)
        candidates = {key(set(t) | tips) for t in comb(shared, 2)}
        base, = [t for t in candidates if "p" not in t]
        if volume6(base):
            moves["strict"] += 1
        else:
            moves["flat"] += 1
            assert base in hull
            candidates.remove(base)
            for t in (owner, incoming):
                boundary.remove(key(set(t)-{"p"}))
            boundary.update(key(set(t)-{"p"}) for t in candidates)
        assert candidates == set(map(key, new))
        i = covered.index(owner)
        covered[i:i+1] = list(map(key, new))
        remaining.remove(incoming)
        audit()
    assert not remaining and covered == words(answer)
    contacts = audit()
    assert contacts == (4*len(covered) - len(boundary) - 3)//2
    rank_text = "" if rank is None else f"rank {rank}, "
    print(f"{name} — {len(vertices)} vertices, {len(hull | marks)} facets, "
          f"{len(covered)} cells, {contacts} interior faces, "
          f"{moves['strict']} strict and {moves['flat']} flat exchanges, "
          f"{rank_text}plane {plane}, sixfold volume {target}")
    return sites, far, locked


def run():
    runs = []
    points = [(0,0), (80,0), (0,80), (67,1), (29,38), (15,19), (43,32), (28,14)]
    far = "013 025 037 057 126 136 245 246 367 457 467"
    runs.append(check_example(
        "Adjacent omissions", points, [1+x*x+y*y for x, y in points], far, far,
        "01 26 07 12 03", "RBRBBRBB", "p013 p037 p057 p457 p245 p246 p126",
        ["25 p245 p025 p405 4025 p402", "47 p457 p467 p567 5647 p564",
         "67 p567 p367 p537 p536 5367", "36 p536 p136 p513 p516 5136"],
        "p013 p037 p057 p537 p513 p516 5136 5367 5647 p564 p405 4025 p402 p246 p126",
        "45"))

    points = [(0,26), (0,0), (26,0), (3,1), (1,4), (5,2), (12,10), (6,12), (5,7)]
    far = "014 026 047 067 123 134 235 256 345 458 478 568 678"
    runs.append(check_example(
        "Monochromatic star", points, [1+x*x+y*y for x, y in points], far, far,
        "12 01 23 02 06 47", "RBRRBBBBB",
        "p014 p047 p067 p026 p256 p235 p345 p134 p123",
        ["45 p345 p458 p358 3458 p348", "47 p047 p478 p048 0478 p078",
         "56 p256 p568 p268 2568 p258", "68 p268 p678 p267 p278 2678"],
        "p014 p048 0478 p078 p067 p026 p267 p278 2678 2568 p258 p235 "
        "p358 3458 p348 p134 p123", "58"))

    prism = ([(0,0), (9,0), (0,9), (2,2), (5,2), (2,5)], [3,3,3,1,1,1],
             "013 134 345 035 025 245 124", "345 0134 1245 0235", "05 13 24")
    path = "p013 p134 p345 p035 p025 p245 p124"
    runs.append(check_example("Prism", *prism, "RBRRBB", path, [], path, prism=True))
    check_example("Prism, diagonal switches", *prism, "RBRBRR",
                  "p013 p035 p345 p134 p124",
                  ["05 p035 p025 p023 p235", "24 p124 p245 p145 p125"],
                  "p013 p023 p235 p345 p134 p145 p125", prism=True)

    points = [(0,26), (0,0), (26,0), (3,22), (1,4), (5,2), (12,10), (6,12), (5,7)]
    far = "014 023 034 125 145 236 256 347 367 458 478 568 678"
    runs.append(check_example(
        "Straight angle", points, [1+x*x+y*y for x, y in points], far, far,
        "0 1 12 23 36 47", "RBRBRBBRB",
        "p014 p145 p458 p478 p678 p367 p347 p034 p023 p236 p256 p125",
        ["56 p256 p568 p268 2568 p258"],
        "p014 p145 p458 p478 p678 p367 p347 p034 p023 p236 p268 2568 p258 p125",
        "68", straight=True))

    points = [(0,0), (26,0), (0,26), (5,7), (7,11), (1,22), (12,2)]
    far = "016 025 035 036 125 145 146 345 346"
    path = "p016 p036 p346 p146 p145 p345 p035 p025 p125"
    runs.append(check_example(
        "Change of coloring", points, [1+x*x+y*y for x, y in points], far, far,
        "06 35 02 01", "RBRRRBB", path, [], path, "14"))
    return runs


if __name__ == "__main__":
    run()
