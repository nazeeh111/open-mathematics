"""Absorb omitted sector 0 of a five-spoke star with true spokes.

Use port i for the face u,i,i+1. In the punctured star, sectors 1--4 form
a row. A restriction of a Hamilton path uses a subset of its three internal
edges, hence partitions the row into runs. Each sector has only its own
available external port. Every endpoint of each run is accounted for by a
port or a global free end; at most two ends are free. A contactless run can
occur only as the entire path. The checks below preserve the disjoint runs
with exactly their old contacts. Extra boundary adjacencies may be unused.

The library contains the original star and the double cone over every
positive triangulation of the projected pentagon. One or two consecutive
base triangles may be replaced by sectors about the axis if their outer
boundary is seen strictly from O. Both decompositions then have identical
boundary and positive signed tetrahedra (link-triangulation.md): the view
from the other pole is a strictly convex vertex figure since all spokes
are exposed. These are local exhaustive tests for the stated library.
"""

from collections import Counter
from functools import cache
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
model = run_path(str(here / "five-spoke.py"))
linkage = run_path(str(here.parent / "degree4/pentagon.py"))
ring = tuple(range(5))
# Match the endpoint owner convention of pentagon.find_cover.
u, a = linkage["old"], linkage["apex"]


def states():
    for used in linkage["choices"]((1, 2, 3)):
        runs = [[1]]
        for i in (1, 2, 3):
            if i not in used:
                runs.append([])
            runs[-1].append(i + 1)
        for ports in linkage["choices"]((1, 2, 3, 4)):
            degree = [
                int(i - 1 in used) + int(i in used) + int(i in ports)
                for i in range(1, 5)
            ]
            if max(degree) > 2 or 8 - sum(degree) > 2:
                continue
            contacts = tuple(tuple(p for p in ports if p in run) for run in runs)
            if len(runs) > 1 and any(not pair for pair in contacts):
                continue
            yield used, ports, contacts


def meshes(signs):
    def side(i, j, k):
        return model["signature"](signs, i, j, k)

    def sectors(poly):
        return [frozenset((a, u, i, j)) for i, j in zip(poly, poly[1:] + poly[:1])]

    def normalized(cells):
        return tuple(sorted(cells, key=sorted))

    results = {normalized(sectors(ring))}
    for pivot in ring:
        poly = ring[pivot:] + ring[:pivot]
        ts = [(poly[0], poly[i], poly[i + 1]) for i in (1, 2, 3)]
        if any(side(*t) <= 0 for t in ts):
            continue
        for chosen in [(), (0,), (1,), (2,), (0, 1), (1, 2)]:
            cells = [
                frozenset((*t, pole))
                for j, t in enumerate(ts)
                if j not in chosen
                for pole in (a, u)
            ]
            if chosen:
                area = set().union(*(ts[j] for j in chosen))
                q = tuple(i for i in poly if i in area)
                if any(
                    side(model["origin"], i, j) <= 0 for i, j in zip(q, q[1:] + q[:1])
                ):
                    continue
                cells += sectors(q)
            results.add(normalized(cells))
    return results


@cache
def possible(cells, contacts):
    solution = linkage["find_cover"](cells, contacts)
    if solution is None:
        return False
    linkage["verify_cover"](cells, contacts, solution)
    return True


def ear_meshes(signs):
    """Independently construct the same library via strictly legal ear moves."""

    def visit(poly, saved):
        star = [frozenset((u, a, x, y)) for x, y in zip(poly, poly[1:] + poly[:1])]
        yield tuple(sorted(saved + star, key=sorted))
        if len(poly) == 3:
            caps = [frozenset((*poly, z)) for z in (a, u)]
            yield tuple(sorted(saved + caps, key=sorted))
            return
        for i, tip in enumerate(poly):
            x, y = poly[i - 1], poly[(i + 1) % len(poly)]
            if model["crossing"](signs, x, y, model["origin"], tip):
                caps = [frozenset((x, y, tip, z)) for z in (a, u)]
                yield from visit(poly[:i] + poly[i + 1 :], saved + caps)
            elif (
                len(poly) == 4 and model["signature"](signs, model["origin"], x, y) == 0
            ):
                far = poly[(i + 2) % 4]
                switched = [frozenset((x, y, z, w)) for z in (a, u) for w in (tip, far)]
                yield tuple(sorted(saved + switched, key=sorted))

    return set(visit(ring, []))


def projected(points, tip, labels):
    # Homogeneous ray determinants give planar orders after positive radial
    # rescaling. Normalize the common orientation by the first radial sector.
    oracle = run_path(str(here.parent / "obstruction/enumerate.py"))

    def side(t):
        d = oracle["orient"](points[tip], *(points[labels[i]] for i in t))
        return (d > 0) - (d < 0)

    raw = tuple(map(side, model["triples"]))
    sign = model["signature"](raw, model["origin"], 0, 1)
    return tuple(sign * x for x in raw)


def check_frozen():
    folder = here.parent / "degree4/pentagon_search"
    fixture = run_path(str(folder / "frozen.py"))
    base = fixture["base"]
    fixed = set(map(frozenset, fixture["fixed"]))
    bypass = list(
        map(
            frozenset,
            ("12qh", "12qx", "23qx", "234q", "34qx", "04qx", "04qt", "01qt", "1qtw"),
        )
    )
    labels = tuple(fixture["points"])
    q = frozenset("q")
    entire = {f | q for f in fixture["hull"](labels) if "q" not in f}
    assert (
        entire - set(bypass) == {frozenset("01qx")} and len(entire) == len(bypass) + 1
    )
    assert base["is_path"](bypass)
    signs = projected(fixture["points"], "q", "01234x")
    assert 0 not in signs
    library = meshes(signs)
    requested = ((1, 2), (3, 4))
    assert not any(possible(c, requested) for c in library)
    names = "01234qx"
    templates = {
        frozenset(frozenset(names[j] for j in t) for t in mesh) for mesh in library
    }
    # The same patch's eight fillings are exhaustively reconstructed in the
    # original eight-point host. frozen.py also enumerates the ten-point host
    # directly and proves that exactly these survive its five fixed cells.
    small = base["FIXED"]
    actual = {
        mesh - small
        for mesh in base["all_tilings"](tuple(base["VERTICES"]))
        if small <= mesh
    }
    assert templates <= actual and (len(templates), len(actual)) == (7, 8)
    assert all(
        fixture["enumerator"]["path_in_dual"](list(fixed | patch)) is None
        for patch in actual
    )
    # In the aligned example the original port pair 1,3 bounds the punctured
    # row when its missing sector is 2; rotate that sector to label zero.
    locked = run_path(str(here / "locked-pentagon.py"))
    points = locked["rim"] + [(0, 0, 0), (0, 0, 1197)]
    signs = projected(points, 5, [2, 3, 4, 0, 1, 6])
    assert 0 in signs and not any(possible(c, ((1, 4),)) for c in meshes(signs))
    assert locked["exhaustive"](0)[0] == (21, 3, 0)


def main():
    all_states = list(states())
    assert Counter(len(c) for _, _, c in all_states) == {1: 4, 2: 15, 3: 3}
    assert len(set(all_states)) == 22
    counts = Counter()
    miss_histogram = Counter()
    types = Counter()
    for signs in model["orientations"]():
        uniform = 0 not in signs
        types[uniform] += 1
        library = meshes(signs)
        assert ear_meshes(signs) == library
        misses = set()
        for edges, ports, contacts in all_states:
            if not any(possible(cells, contacts) for cells in library):
                counts[uniform, contacts] += 1
                misses.add(contacts)
        miss_histogram[len(misses)] += 1
        incident_flip = any(
            model["crossing"](signs, (i - 1) % 5, (i + 1) % 5, model["origin"], i)
            for i in (0, 1)
        )
        assert incident_flip == (not misses)
        assert incident_flip == (((1, 2), (3, 4)) not in misses)
        assert any(possible(c, ((1, 4), (2, 3))) for c in library)
        assert not any(possible(c, ((1, 3), (2, 4))) for c in library)
    assert types == {True: 186, False: 755}
    expected = {
        (True, ((1, 2), (3, 4))): 45,
        (False, ((1, 2), (3, 4))): 255,
        (False, ((1, 4),)): 40,
        (False, ((1, 2), (4,))): 20,
        (False, ((1,), (3, 4))): 20,
    }
    assert counts == expected
    assert miss_histogram == {0: 641, 1: 260, 3: 40}
    for (uniform, contacts), n in sorted(counts.items()):
        print(
            "uniform" if uniform else "nonuniform",
            contacts,
            f"fails in {n}/{types[uniform]} types",
        )
    check_frozen()
    print("22 states per type. Both local libraries coincide on 941 types.")
    print(
        "Frozen uniform example: 7 template fillings, 8 actual fillings, no exterior-preserving repair."
    )


if __name__ == "__main__":
    main()
