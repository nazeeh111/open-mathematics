"""Exact certificates for Joining two degree-four stars.
Run with Python 3.10+ and assertions enabled. All coordinates are positive
homogeneous representatives in the chart stated in the article.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations


def word(sequence):
    return "".join(sorted(sequence))


def cells(line):
    return tuple(map(word, line.split()))


def linear(*terms):
    return tuple(sum(k * row[i] for k, row in terms) for i in range(4))


def wedge(u, v):
    return (u[0]*v[1] - u[1]*v[0], u[0]*v[2] - u[2]*v[0],
            u[0]*v[3] - u[3]*v[0], u[1]*v[2] - u[2]*v[1],
            u[1]*v[3] - u[3]*v[1], u[2]*v[3] - u[3]*v[2])


def determinant(u, v, w, z):
    a, b, c, d, e, f = wedge(u, v)
    g, h, i, j, k, l = wedge(w, z)
    return a*l - b*k + c*j + d*i - e*h + f*g


class Configuration:
    def __init__(self, points, chart):
        self.points = points
        assert all(sum(x*y for x, y in zip(row, chart)) > 0
                   for row in points.values())

    @lru_cache(None)
    def det(self, t):
        return determinant(*(self.points[v] for v in t))

    @lru_cache(None)
    def faces(self, t):
        assert t == word(t) and len(set(t)) == len(t) == 4 and self.det(t)
        sign = 1 if self.det(t) > 0 else -1
        return tuple((t[:i]+t[i+1:], sign * (-1)**i) for i in range(4))

    def shell(self, mesh):
        """Check multiplicities and return the oriented boundary."""
        assert len(set(mesh)) == len(mesh)
        counts = Counter(face for t in mesh for face in self.faces(t))
        assert all(n == 1 for n in counts.values())
        return {f: s for f, s in counts if (f, -s) not in counts}

    def hull(self, mesh):
        """Check the boundary by independent supporting planes."""
        points = self.points
        facets = set()
        for tri in combinations(sorted(points), 3):
            t = "".join(tri)
            vals = {v: self.det(t+v) for v in points}
            assert any(vals.values())
            if min(vals.values()) >= 0 or max(vals.values()) <= 0:
                facets.add(word(v for v in vals if not vals[v]))
        for v in points:
            common = set(points)
            for f in facets:
                if v in f:
                    common.intersection_update(f)
            assert common == {v}
        shell = self.shell(mesh)
        for f, s in shell.items():
            assert all(s*self.det(f+v) <= 0 for v in points)
        for f in facets:
            pieces = [t for t in shell if set(t) <= set(f)]
            assert len(pieces) == len(f)-2
        assert all(any(set(t) <= set(f) for f in facets) for t in shell)
        for edge in ["pa", "pb", "ab"]:
            assert any(set(edge) <= set(f) for f in facets)
        assert min(self.det("pab"+v) for v in points) < 0
        assert max(self.det("pab"+v) for v in points) > 0
        assert {v for v in points if not self.det("pab"+v)} == set("pab")
        return facets

    def fillings(self, vertices, target):
        """Branch at an outstanding oriented triangle. Necessity suffices."""
        options = defaultdict(list)
        for row in combinations(sorted(vertices), 4):
            t = "".join(row)
            if self.det(t):
                for face in self.faces(t):
                    options[face].append(t)

        def extend(open_faces, seen, mesh):
            if not open_faces:
                assert self.shell(mesh) == target
                yield mesh
                return
            pair = min(open_faces.items(), key=lambda f: (len(options[f]), f))
            for t in options[pair]:
                todo = open_faces.copy()
                used = seen.copy()
                for f, s in self.faces(t):
                    if f not in seen:
                        todo[f] = -s
                        used.add(f)
                    elif todo.get(f) == s:
                        del todo[f]
                    else:
                        break
                else:
                    yield from extend(todo, used, mesh + (t,))

        return list(extend(target, set(target), ()))

    def change(self, mesh, old, new, flat=None):
        old, new = set(cells(old)), set(cells(new))
        assert old <= mesh and not mesh & new
        assert set("".join(old)) == set("".join(new))
        before, after = self.shell(old), self.shell(new)
        if flat is not None:
            assert not self.det(word(flat))

            def same(t):
                return set(t) <= set(flat)

            assert sum(map(same, before)) == sum(map(same, after)) == 2
            assert {t: s for t, s in before.items() if not same(t)} == \
                   {t: s for t, s in after.items() if not same(t)}
        else:
            assert before == after
        out = (mesh-old) | new
        self.shell(out)
        return out


def adjacent(t, u):
    return len(set(t) & set(u)) == 3


def walk(mesh, route):
    assert set(route) == set(mesh) and len(route) == len(mesh)
    assert all(adjacent(t, u) for t, u in zip(route, route[1:]))


def owner(mesh, f):
    t, = [t for t in mesh if set(f) <= set(t)]
    return t


def passage(mesh, ends):
    """Two disjoint spanning paths. Either pairing is allowed."""
    a, b, c, d = [owner(mesh, f) for f in ends]
    if a == b or c == d:
        return False

    def routes(t, available, targets):
        if t in targets:
            yield t, available
            return
        for u in available:
            if adjacent(t, u):
                yield from routes(u, available-{u}, targets)

    for end, rest in routes(a, set(mesh)-{a, b}, {c, d}):
        for _, left in routes(b, rest, {c, d}-{end}):
            if not left:
                return True
    return False


STAR = cells("pxab pxbc pxcd pxda prab prbq prqs prsa")
OTHER = cells("pxar pxbr pxbc pxcd pxda prbq prqs prsa")
MARKS = ("pbc", "pda", "pbq", "psa")
SINGLE = cells("qpab pxab pxbc pxcd pxda")
HOST = ("qpb", "qab", "pbc", "pda")
UNIT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def double(u=1, k=0, l=1, z=0, height=2, extended=False, shift=3):
    """Basis p,a,c,b. The b coefficients in x and r are -k/10 and -z/10 relative to c and q."""
    g = dict(zip("pacb", UNIT))
    g.update(q=(height, shift, -1, 4), d=(4, -1, 1, -1), s=(4+height, shift-1, -1, 3))
    g["x"] = (-10*u, 10, 10, -k)
    g["r"] = (10*(height-l), 10*(shift+1), -10, 40-z)
    for h, v in zip("ef", "ds"):
        g[h] = linear((20, g["p"]), (20, g[v]), (-1, g["a"]), (-1, g["b"]))
    if extended:
        assert (u, k, l, z, height) == (1, 0, 1, 0, 2)
        g.update(g=(8, -4, 3, 2000), h=(14, 5, -3, 2012),
                 i=(11, -7, 5, 10000000), j=(21, 8, -5, 10000020))
    return Configuration(g, (1, 2, 6, 2))


def single(y=18, height=0):
    g = dict(zip("pacx", UNIT))
    g.update(b=(-1, 1, 1, -1), d=(50, -20, -4, 10), q=(height, y, 7, -10))
    g["e"] = linear((100, g["p"]), (100, g["d"]), (-1, g["a"]), (-1, g["b"]))
    g["f"] = linear((100, g["q"]), (100, g["b"]), (-1, g["a"]), (-1, g["p"]))
    return Configuration(g, (2, 2, 20, 15))


def check_words(mesh, route):
    short, long = word("pbcq"), cells(route)
    assert owner(mesh, "pbc") == owner(mesh, "pbq") == short
    assert owner(mesh, "pda") == long[0] and owner(mesh, "psa") == long[-1]
    walk(mesh-{short}, long)
    assert passage(mesh, MARKS)
    left, right = cells("pbcd pbde pade"), cells("pbqs pbsf pasf")
    route = left + long + right[::-1] + (short,)
    walk(set(left+right) | mesh, route)
    assert adjacent(route[-1], route[0])


def strict(cfg):
    out = cfg.change(set(STAR), "pxab prab", "paxr pbxr abxr")
    out = cfg.change(out, "pbxr pbrq", "pbqx bqrx pqrx")
    out = cfg.change(out, "pbqx pbcx", "pbcq bcqx pcqx")
    check_words(out, "padx pcdx pcqx bcqx bqrx abrx aprx pqrx pqrs pars")
    return out


def flat(cfg, aligned, both=False):
    if both:
        assert aligned
        out = cfg.change(set(STAR), "pxab pxbc pxcd pxda", "pabc pacd abcx acdx")
    else:
        out = cfg.change(set(STAR), "pxab pxbc", "pabc pacx abcx")
    if aligned:
        out = cfg.change(out, "prab prbq prqs prsa", "pabq abqr paqs aqrs")
    else:
        out = cfg.change(out, "prab prbq", "pabq praq abqr")
    out = cfg.change(out, "pabc pabq", "pbcq pacq abcq")
    out = cfg.change(out, "abcq abqr", "abcr acqr bcqr")
    if aligned:
        out = cfg.change(out, "pacq acqr paqs aqrs", "parc prqc prqs prsa")
        if both:
            out = cfg.change(out, "parc pacd", "pard pcdr acdr")
            check_words(out, "pard pcdr acdr xacd abcx abcr bcqr pcqr prqs prsa")
        else:
            out = cfg.change(out, "xabc rabc", "axrc bxrc", "abxr")
            check_words(out, "pxda pxcd pacx parc axrc bxrc bcqr prqc prqs prsa")
    else:
        check_words(out, "pxda pxcd pacx abcx abcr bcqr acqr pacq praq prqs prsa")
    return out


def positive():
    for u, k in [(1, 0), (1, 5), (0, 5)]:
        for l, z in [(1, 0), (1, 5), (0, 5)]:
            cfg = double(u, k, l, z, 5)
            outer = cells("pbcd pbde pade pbqs pbsf pasf")
            assert cfg.hull(STAR+outer) == cfg.hull(tuple(strict(cfg))+outer)
    for z in [0, 5]:
        cfg = double(1, 5, 1, z, 2)
        outer = cells("pbcd pbde pade pbqs pbsf pasf")
        assert cfg.hull(STAR+outer) == cfg.hull(tuple(flat(cfg, not z))+outer)
    cfg = double(shift=4)
    assert cfg.hull(STAR+outer) == cfg.hull(tuple(flat(cfg, True, True))+outer)
    print("Strict seam: nine local types. Flat seam: three local types.")

    cfg = single(22)
    outer = cells("pbcd pbde pade pbqf abqf")
    out = cfg.change(set(SINGLE), "pxab pxbc", "pabc pacx abcx")
    out = cfg.change(out, "pacx pxcd pxda", "pacd xacd")
    out = cfg.change(out, "pabc qpab", "pbcq pacq abcq")
    out = cfg.change(out, "pacd pacq", "padq pcdq acdq")
    assert cfg.hull(SINGLE+outer) == cfg.hull(tuple(out)+outer)
    assert owner(out, "qpb") == owner(out, "pbc") == word("pbcq")
    assert owner(out, "qab") == word("abcq") and owner(out, "pda") == word("padq")
    walk(out-{word("pbcq")}, cells("abcq abcx acdx acdq pcdq padq"))
    assert passage(out, HOST)
    route = cells("pbcd pbde pade padq pcdq acdq acdx abcx abcq abqf pbqf pbcq")
    walk(set(outer) | out, route)
    assert adjacent(route[-1], route[0])
    print("One opposing cell: successful refilling with qd through pac.")



def single_strict():
    outer = cells("pbcd pbde pade pbqf abqf")
    for height in [-1, 1]:
        cfg = single(18, height)
        before = cfg.hull(SINGLE+outer)
        assert all(not (v in f and "p" in f) for v in "xcd" for f in before)
        out = cfg.change(set(SINGLE), "pxab pxbc", "pabc pacx abcx")
        out = cfg.change(out, "pabc qpab", "pbcq pacq abcq")
        if height > 0:
            out = cfg.change(out, "pacq pacx", "pqax pqcx qxac")
            order = "pxda pxcd pqcx pqax qxac abcx abcq"
        else:
            out = cfg.change(out, "abcq abcx", "qxab qxbc qxac")
            order = "pxda pxcd pacx pacq qxac qxbc qxab"
        route = cells("pbcd pbde pade") + cells(order) + cells("abqf pbqf pbcq")
        walk(set(outer) | out, route)
        assert adjacent(route[0], route[-1]) and passage(out, HOST)
        assert cfg.hull(tuple(out)+outer) == before
    print("One opposing cell: both strict exits.")


def one_cost():
    """Check the shorter orders and the exact boundary of the four-move example."""
    for y in [12, 22, 35, 38]:
        cfg = single(y)
        left = cells("pbcd pbde pade")
        if y == 12:
            points = cfg.points.copy()
            points.update(d=(50, -8, -4, 10), e=(200, -17, -9, 15))
            cfg = Configuration(points, (2, 2, 6, 2))
            left = cells("pbce pcde pade")
        outer = left + cells("pbqf abqf")
        before = cfg.hull(SINGLE+outer)
        assert all(not (v in f and "p" in f) for v in "xcd" for f in before)
        if y == 35:
            assert y*4 == 7*20
            out = cfg.change(set(SINGLE), "pxab pxbc", "pabc pacx abcx")
            out = cfg.change(out, "pacx pxcd pxda", "pacd xacd")
            out = cfg.change(out, "pabc qpab", "pbcq pacq abcq")
            out = cfg.change(out, "pacd pacq", "padq pcdq acdq")
            route = left + cells("padq pcdq acdq acdx abcx abcq abqf pbqf pbcq")
        else:
            out = cfg.change(set(SINGLE), "qpab pxab", "pqax pqbx abqx")
            if y == 12:
                out = cfg.change(out, "pxbc pxcd", "pbcd xbcd pxbd")
                route = left + cells("pxda apqx abqx abqf pbqf pbqx pxbd xbcd pbcd")
            if y == 22:
                out = cfg.change(out, "pbqx pxbc", "pbcq bcqx pcqx")
                out = cfg.change(out, "pcqx pxcd", "pqdx pqdc qdcx")
                route = left + cells("pxda apqx pqdx pqdc qdcx bcqx abqx abqf pbqf pbcq")
            if y == 38:
                out = cfg.change(out, "pxda apqx", "pqad pqdx aqdx")
                route = left + cells("pqda aqdx abqx abqf pbqf pbqx pqdx pxcd pxbc")
        walk(tuple(out)+outer, route)
        assert adjacent(route[0], route[-1]) and passage(out, HOST)
        assert cfg.hull(tuple(out)+outer) == before
    print("One opposing cell: both two-step constructions and the three- and four-step cases.")


def other_aligned():
    """The zero, negative and boundary alternatives for the sign of U+BD."""
    for n in [-1, -2, -4]:
        points = double().points.copy()
        points.update(d=(n, 1-n, 4, -4), e=(80, -4, 3, -4))
        cfg = Configuration(points, (1, 2, 6, 2))
        left, right = cells("pbce pcde pade"), cells("pbqs pbsf pasf")
        before = cfg.hull(STAR+left+right)
        assert all(not (v in f and "p" in f) for v in "xcqr" for f in before)
        assert max(map(len, before)) == (5 if n == -4 else 4)
        out = cfg.change(set(STAR), "pxab pxbc pxcd pxda", "pabc pacd abcx acdx")
        out = cfg.change(out, "prab prbq prqs prsa", "pabq abqr paqs aqrs")
        out = cfg.change(out, "pabc pabq", "pbcq pacq abcq")
        if n == -1:
            out = cfg.change(out, "pacd pacq", "pdaq pcdq acdq")
            order = "pdaq pcdq acdq xacd abcx abcq abqr aqrs paqs"
        else:
            out = cfg.change(out, "abcq abqr", "abcr acqr bcqr")
            out = cfg.change(out, "pacq acqr paqs aqrs", "parc prqc prqs prsa")
            out = cfg.change(out, "xabc rabc", "axrc bxrc", "abxr")
            if n == -4:
                out = cfg.change(out, "xarc xacd", "rdac rdcx", "xard")
            else:
                out = cfg.change(out, "xarc xacd", "rdac rdcx rdax")
            order = "pacd parc rdac " + ("rdax " if n != -4 else "") + \
                    "rdcx xbrc bcqr prqc prqs prsa"
        path = left + cells(order) + right[::-1] + cells("pbcq")
        walk(tuple(out)+left+right, path)
        assert adjacent(path[0], path[-1]) and passage(out, MARKS)
        assert cfg.hull(tuple(out)+left+right) == before
    print("Three further aligned cases, including a pentagonal facet.")


def cores():
    """The three determinant patterns and the eight choices of diagonals."""
    counts = []
    for u, l in [(1, 1), (2, 1), (1, 2)]:
        points = dict(zip("pacb", UNIT))
        points.update(x=(-u, 1, 1, 0), r=(u, 4, -1, 4), q=(u+l, 3, -1, 4))
        cfg = Configuration(points, (1, 2, 6, 2))
        initial = cells("pxab pxbc prab prbq")
        assert cfg.hull(initial) == set(cells("abrx apqr bqr bcp bcx acpx bpq"))
        row = []
        for left in [0, 1]:
            for right in [0, 1]:
                for seam in [0, 1]:
                    front = ("pac acx" if left else "pax pcx")
                    back = ("pqa arq" if right else "pra pqr")
                    rim = ("axr bxr" if seam else "abx abr")
                    target = {}
                    for t in cells(" ".join(["pbc pbq xbc rbq", front, back, rim])):
                        values = [cfg.det(t+v) for v in points]
                        assert min(values)*max(values) == 0 and any(values)
                        target[t] = 1 if min(values) < 0 else -1
                    marks = ("pbc", "acx" if left else "pcx",
                             "pbq", "arq" if right else "pqr")
                    lists = cfg.fillings(points, target)
                    assert len(lists) == len({frozenset(m) for m in lists})
                    assert not any(passage(m, marks) for m in lists)
                    row.append(len(lists))
        print("U,L =", (u, l), "core counts", row)
        counts.append(row)
    assert counts == [[1, 5, 3, 2, 3, 2, 4, 2],
                      [1, 6, 3, 2, 3, 3, 4, 3],
                      [1, 6, 3, 3, 3, 2, 4, 3]]
    print("All", sum(map(sum, counts)), "core lists excluded.")


def exclude(cfg, initial, ends, expected):
    lists = cfg.fillings(set("".join(initial)), cfg.shell(initial))
    assert len(lists) == len({frozenset(m) for m in lists}) == expected
    assert not any(passage(m, ends) for m in lists)
    print("chains", len(lists), "by cell count", sorted(Counter(map(len, lists)).items()),
          "pairs of paths", 0)
    return lists


def negative():
    cfg = single()
    left = cells("pbcd pbde pade")
    right = cells("pbqf abqf")
    hull = cfg.hull(SINGLE+left+right)
    smaller = Configuration({v: t for v, t in cfg.points.items() if v != "f"}, (2, 2, 20, 15))
    old = smaller.hull(SINGLE+left)
    assert {f for f in old if "p" not in f} == set(cells("abx bcx cdx adx bcd bde ade abq"))
    assert {f for f, s in smaller.shell(SINGLE+left).items()
            if cfg.det(f+"f")*s > 0} == set(cells("pbq abq"))
    assert len(hull) == 14 and all(len(f) == 3 for f in hull)
    assert all(not (v in f and "p" in f) for v in "xcd" for f in hull)
    assert cfg.det("acqx") == 0
    walk(SINGLE+left+right, right+cells("qpab pxab pxbc pxcd pxda")+left[::-1])
    print("One star")
    exclude(cfg, SINGLE, HOST, 7)
    for outer_cells, mark, n in [("qpab pxab pxbc", "pcx", 5),
                                ("qpab pabc abcx", "acx", 2)]:
        print("Six-vertex residual, contact", mark)
        exclude(cfg, cells(outer_cells), ("qpb", "qab", "pbc", mark), n)

    cfg = double(extended=True)
    left = cells("pbci pcgi pcdg pdeg pade")
    right = cells("pbqj pqhj pqsh pfsh pasf")
    hull = cfg.hull(STAR+left+right)
    assert {f for f in hull if len(f) > 3} == {"abrx"}
    assert hull == cfg.hull(OTHER+left+right)
    assert all(sum(v in f for f in hull) >= 4 for v in cfg.points)
    assert all(sum(v in f for f in hull) == 4 for v in "xr")
    assert all(sum(v in f for f in hull) == 5 for v in "cdqs")
    assert {v for v in cfg.points if all(v not in f or "p" not in f for f in hull)} == set("xcdqrs")
    assert {f for f in hull if set(f) <= set("xcdqrs")} == {"cdx", "qrs"}
    walk(left, left)
    walk(right, right)
    walk(STAR+left+right, left+cells("pxda pxcd pxbc pxab prab prbq prqs prsa")+right[::-1])
    print("Two stars, diagonal ab")
    exclude(cfg, STAR, MARKS, 11)
    print("Two stars, diagonal xr")
    exclude(cfg, OTHER, MARKS, 11)


if __name__ == "__main__":
    assert __debug__, "Run without -O."
    negative()
    positive()
    single_strict()
    one_cost()
    other_aligned()
    cores()
