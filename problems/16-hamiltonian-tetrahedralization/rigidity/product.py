"""Check the determinant signs of simultaneous attachments and two actual splices.

Use homogeneous integer rows with positive final coordinate (X,Y,Z,W) for Cartesian (X/W,Y/W,Z/W).
The small test covers every relevant determinant, including the case of
two exterior labels in a single other block. The large test runs on
the full 1,601-vertex example and its verified Hamiltonian cycle.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, pairwise, product
import json
from math import gcd, lcm
from pathlib import Path
import sys

from predicates import det, general, orient, sgn, supports

if not __debug__:
    raise SystemExit("enable assertions")

HERE = Path(__file__).resolve().parent
PENT = HERE.parent / "pentagons"
F = frozenset


def boundary(cells):
    incidences = defaultdict(list)
    for cell in cells:
        t = F(cell)
        assert len(t) == 4
        for v in t:
            incidences[t - {v}].append(v)
    assert all(len(t) in (1, 2) for t in incidences.values())
    return sorted(tuple(sorted(f)) for f, t in incidences.items() if len(t) == 1)


def host(m):
    n = 5*m+2
    p = [[Q(int(j == i)) for i in range(3)] for j in range(4)]
    # Stack just beyond the last triangular face.
    while len(p) < n:
        p.append([(101*sum(c[1:])/3-c[0])/100 for c in zip(*p[-4:])])
    D = lcm(*(v.denominator for row in p for v in row))
    rows = [[int(x*D) for x in row]+[1] for row in p]
    cells = [list(range(i, i+4)) for i in range(n-3)]
    faces = boundary(cells)
    supports(rows, faces)
    seams = [(i, i+1, i+3) for i in range(1, n-4, 5)]
    assert len(seams) == m and all(f in faces for f in seams)
    return rows, cells, seams


def frame_coords(basis, vertex):
    sign = sgn(det(*basis))
    assert sign
    return tuple(sign*det(*basis[:j], vertex, *basis[j+1:]) for j in range(4))


def frame(rows, seam, opposite):
    a, b, c = seam
    return [rows[a], rows[b], rows[c], [x-y for x, y in zip(rows[a], rows[b+1 if opposite is None else opposite])]]


def weights(k):
    return (5+3*k, 7+5*k*k, 11+2*k)


def join(rows, seam, weights3, local, face, tip, scale, opposite=None):
    """Place a copy with t = 1/scale. Return its label map and the two bases."""
    basis = [local[v] for v in (*face, tip)]
    support = frame(rows, seam, opposite)
    mapping = dict(zip(face, seam))
    den = sum(weights3)
    assert scale > 0 and min(weights3) > 0
    for v, site in enumerate(local):
        if v in face:
            continue
        z = frame_coords(basis, site)
        assert z[-1] > 0
        # Multiply all four projective coordinates by den * scale**3.
        coef = [den*scale**j*z[j]+w*z[3]*scale**3 for j, w in enumerate(weights3)]
        coef.append(den*z[3]*scale**2)
        out = [sum(a*b for a, b in zip(col, coef)) for col in zip(*support)]
        assert out[-1] > 0
        unit = gcd(*out)
        mapping[v] = len(rows)
        rows.append([x//unit for x in out])
    return mapping, support, basis


def octa(eps):
    base = [[s*int(k == j) for j in range(3)] for k in range(3) for s in (1,-1)]
    # Change the side of a formerly equatorial quadruple.
    return [[100000*x+(i+1), 100000*y+(i+1)**2,
             100000*z+(i+1)**3+eps*1000*int(i == 1), 1]
            for i, (x, y, z) in enumerate(base)]


def signs():
    m = 3
    variants = [octa(-1), octa(1)]
    seam_q = (0, 2, 4)
    private_q = {1, 3, 5}
    faces = list(product((0,1), (2,3), (4,5)))
    assert all(general(v) for v in variants)
    assert supports(variants[0], faces) == supports(variants[1], faces)
    assert orient(variants[0], range(4))*orient(variants[1], range(4)) < 0
    expected = {}
    bundled = defaultdict(set)
    counts = Counter()
    changed = set()
    for word in product(range(2), repeat=m):
        rows, cells, seams = host(m)
        facets = [f for f in boundary(cells) if f not in seams]
        blocks = []
        index = {}
        for i, q in enumerate(word):
            mapping, ambient, basis = join(rows, seams[i], weights(i), variants[q], seam_q, 1, 2**180)
            inv = {v: k for k, v in mapping.items()}
            private = {mapping[k] for k in private_q}
            for v in private:
                index[v] = i
            facets.extend(tuple(mapping[v] for v in f) for f in faces if f != seam_q)
            blocks.append((inv, private, sgn(det(*basis)*det(*ambient))))
        supports(rows, facets)
        for i, (inv, private, factor) in enumerate(blocks):
            for t in combinations(range(len(rows)), 4):
                outer = [v for v in t if v not in inv]
                collapsed = [inv.get(v, seam_q[0]) for v in t]
                survivor = len(set(collapsed)) == 4
                test = len(private.intersection(t)) >= 2
                if not test and not survivor:
                    continue
                sign = factor*sgn(orient(rows, t))
                assert sign
                if survivor:
                    assert sign == sgn(orient(variants[word[i]], collapsed))
                    counts["survive"] += 1
                    if len(private.intersection(t)) == 1 and outer:
                        counts["one private, one exterior"] += 1
                if not test:
                    continue
                free = iter(k for k in seam_q if k not in [inv.get(v) for v in t])
                image = [inv[v] if v in inv else next(free) for v in t]
                quotient = sign*sgn(orient(variants[word[i]], image))
                dep = None
                if len(outer) == 2:
                    j = index.get(outer[0])
                    if j is not None and index.get(outer[1]) == j:
                        dep = word[j]
                        counts["coalescing"] += 1
                        bundled[i, t].add(quotient)
                assert expected.setdefault((i,t,dep),quotient) == quotient
                if not outer and set(image) == set(range(4)):
                    changed.add((i,sign))
                counts["two private or more"] += 1
    assert len(changed) == 2*m
    assert counts["one private, one exterior"] and counts["coalescing"]
    varying = sum(len(v) == 2 for v in bundled.values())
    assert varying
    print("eight small products, sign tests", sorted(counts.items()), flush=True)
    print("distinct tests needing the second block", varying, flush=True)

def support_outside(rows, mapping, ambient, basis, weights3, scale, FQ, local, seam_q):
    """Exact sufficient inequality for all paired remote-point support tests.

    The first three inverse coordinates of an external point (fourth
    coordinate normalized to -1) are bounded below simultaneously.
    This reduces the comparisons to one pass over the external points
    followed by one pass over the supporting planes.
    """
    den = sum(weights3)
    for v in set(range(len(rows))) - set(mapping.values()):
        *y, h = frame_coords(ambient, rows[v])
        assert h < 0
        assert all(2*den*c >= h*scale*w for c, w in zip(y, weights3))
    for f in FQ:
        if F(f) == F(seam_q):
            continue
        a, b, c = (local[v] for v in f)
        test = [det(a, b, c, v) for v in basis]
        side = sgn(sum(test[:3]))
        assert side and all(side*v >= 0 for v in test)
        # All basis labels are in the verified local block.
        assert side*(sum(test[j]*scale**(3-j)*w for j, w in enumerate(weights3))
                     - 2*den*test[3]) > 0


def add_quadrilaterals(rows, cells, seams):
    # Projective images of square pyramids have quadrilateral bases.
    square = [[-1,-1,0,1], [1,-1,0,1], [1,1,0,1], [-1,1,0,1], [0,0,1,1]]
    changes = {}
    bases = []
    scale = 2**32
    for a, _, _ in seams:
        j = a+1
        f = (j, j+2, j+3)
        tip = j+1
        assert set(cells[j]) == set(f) | {tip}
        mp, _, _ = join(rows, f, (2,3,4), square, (0,4,1), 2, scale, tip)
        bases.append(F(mp[i] for i in range(4)))
        route = [(4,0,3), (0,1,3), (1,2,3), (2,3,4), (2,4,1)]
        changes[j] = [F([tip]+[mp[v] for v in t]) for t in route]
    return changes, bases


def actual(quadrilaterals=False, export_to=None):
    data = json.loads((PENT / "k26.json").read_text())
    patch = json.loads((PENT / "patch.json").read_text())
    t = data["apex"]
    array, = [u for u in data["patches"] if t in u]
    assert array[7] == t and patch["faces"][18] == [6, 15, 10]
    root = set(array) - {array[v] for v in patch["rim"]}
    # Child contacts share 10. Host contacts share the second site.
    seam_q = tuple(array[v] for v in (10, 6, 15))
    local = [v+[1] for v in data["vertices"]]
    Qcells = data["cycle"]
    FQ = boundary(Qcells)
    near = set().union(*(set(f) for f in FQ if set(f) & set(seam_q)))
    assert near <= root
    pivot, = [j for j, f in enumerate(Qcells) if F(seam_q) <= set(f)]
    rest = Qcells[pivot+1:] + Qcells[:pivot]
    if not F(seam_q[:2]) <= F(rest[0]):
        rest.reverse()
    assert F(rest[0]) & F(seam_q) == F(seam_q[:2])
    assert F(rest[-1]) & F(seam_q) == F((seam_q[0], seam_q[2]))

    # The preceding pentagons/audit.py replay certifies each local hull.
    # The outside comparisons below use only rational inequalities.
    m = 2
    rows, cells, seams = host(m)
    out = {i: [F(f)] for i, f in enumerate(cells)}
    bases = []
    if quadrilaterals:
        changed, bases = add_quadrilaterals(rows, cells, seams)
        out.update(changed)
    before = [t for i in range(len(out)) for t in out[i]]
    assert all(len(a & b) == 3 for a, b in pairwise(before))
    n0 = len(rows)
    old = [f for f in boundary(before) if f not in seams]
    scale = 2**200
    jobs = [join(rows, s, weights(i), local, seam_q, t, scale) for i, s in enumerate(seams)]
    wanted = set(old)
    flats = Counter()
    for f in old:
        plane = next((Fq for Fq in bases if set(f) <= Fq), F(f))
        outside = {sgn(orient(rows, (*f, v))) for v in set(range(len(rows))) - plane}
        assert len(outside) == 1 and 0 not in outside
        if len(plane) == 4:
            assert orient(rows, plane) == 0
            flats[plane] += 1
    assert flats == Counter({b: 2 for b in bases}) and n0 == 5*m+2+2*len(bases)
    for i, (mapping, ambient, basis) in enumerate(jobs):
        support_outside(rows, mapping, ambient, basis, weights(i), scale, FQ, local, seam_q)

        def placed(cell):
            return F(mapping[v] for v in cell)

        for f in FQ:
            if F(f) != F(seam_q):
                wanted.add(tuple(sorted(placed(f))))
        for cell in Qcells:
            old_sign = orient(local, cell)
            new_sign = orient(rows, [mapping[v] for v in cell])
            assert old_sign*new_sign*det(*basis)*det(*ambient) > 0
        a, b, c = seams[i]
        p = a+2
        q = mapping[t]
        # All three barycentric coefficients of the crossing are positive.
        assert orient(rows, (a,b,c,p))*orient(rows, (a,b,c,q)) < 0
        signs = {sgn(orient(rows, (p,q,l,r))) for l, r in [(a,b), (b,c), (c,a)]}
        assert len(signs) == 1 and 0 not in signs
        out[a] = [F((p,q,a,b))] + [placed(f) for f in rest] + [F((p,q,a,c)), F((p,q,b,c))]
    path = [cell for i in range(len(cells)) for cell in out[i]]
    assert len(rows) == 1603*m+2+2*len(bases)
    assert len(path) == len(set(path)) == len(before)+m*(len(Qcells)+1)
    assert set(boundary(path)) == wanted and len(wanted) == 2*len(rows)-4
    assert all(len(a & b) == 3 for a, b in pairwise(path))
    assert all(orient(rows, c) != 0 for c in path)
    incidences = defaultdict(list)
    for cell in path:
        for v in cell:
            f = tuple(sorted(cell - {v}))
            incidences[f].append(sgn(orient(rows, (*f, v))))
    assert all(len(s) == 1 or sorted(s) == [-1, 1] for s in incidences.values())
    print("two copies, vertices, tetrahedra, true facets, quadrilaterals",
          len(rows), len(path), len(wanted)-len(bases), len(bases), flush=True)
    print("local seam, contacts", seam_q, F(rest[0]) & F(seam_q), F(rest[-1]) & F(seam_q))
    # Use canonical JSON for an optional export. No disk writes by default.
    export = json.dumps({"points": rows, "path": list(map(sorted, path))}, separators=(",", ":"))
    print("ordered mesh, canonical JSON SHA-256", sha256(export.encode()).hexdigest())
    if export_to is not None:
        with export_to.open("x") as fp:
            fp.write(export)


if __name__ == "__main__":
    args = sys.argv[1:]
    assert not args or (len(args) == 2 and args[0] == "--export")
    signs()
    for sq, name in [(False, "triangles"), (True, "quadrilaterals")]:
        target = Path(args[1]) / (name+".json") if args else None
        actual(sq, target)
