"""Verify the two-tip comparison and the all-realizations fixed-apex repair."""

import json
from itertools import pairwise
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
geom = run_path(str(HERE / "traceable-cover-coordinates.py"))
crossing = run_path(str(HERE / "two-round-coordinates.py"))["crossing"]
crosses = run_path(str(HERE.parent / "specialization/facet-neighbor-flips.py"))["crosses"]


def read(name):
    return json.loads((HERE / name).read_text())


def transit(mesh, entry, exit_face):
    (first,) = (t for t in mesh if entry <= t)
    (last,) = (t for t in mesh if exit_face <= t)

    def extend(path, remaining):
        if path[-1] == last:
            return path if not remaining else None
        for t in sorted(remaining, key=sorted):
            if len(t & path[-1]) == 3:
                route = extend(path + [t], remaining - {t})
                if route is not None:
                    return route
        return None

    path = extend([first], mesh - {first})
    assert path is not None
    return path


def check():
    points = read("traceable-cover-coordinates.json")
    source = read("traceable-boundary-example.json")
    data = read("traceable-cover.json")
    bases = list(map(frozenset, source["facets"]))
    boundary = set(map(frozenset, data["facets"]))
    groups = [set() for f in bases]
    for f, group in zip(data["facets"], data["groups"]):
        groups[group].add(frozenset(f))
    assert len(boundary) == 562 and all(geom["strictly_supports"](points, f) for f in boundary)
    site, U = 42, frozenset((27, 143, 144))
    assert U in groups[site] and bases[site] == frozenset((24, 25, 27))
    across = [f for f in boundary if len(U & f) == 2]
    assert len(across) == 3 and len({v for f in across for v in f - U}) == 3
    original = source["path"]
    pivot = original.index(site)
    rotated = original[:pivot + 1] + original[pivot + 1:][::-1]
    outcomes = []
    for apex, mate, order, other_port in [(149, 147, original, 45), (147, 149, rotated, 41)]:
        assert len(order) == len(bases) and set(order) == set(range(len(bases)))
        assert all(len(bases[a] & bases[b]) == 2 for a, b in pairwise(order))
        k = order.index(site)
        assert {order[k-1], order[k+1]} == {46, other_port}
        (neighbor,) = (f for f in across if mate in f)
        old = [f | {apex} for f in (U, neighbor)]
        axis = old[0] ^ old[1]
        seam = old[0] & old[1]
        new = {axis | (seam - {v}) for v in seam}
        mesh = {f | {apex} for f in boundary if apex not in f}
        assert set(old) <= mesh and mesh.isdisjoint(new)
        row = []
        for h, j in enumerate(order):
            part = {f | {apex} for f in groups[j] if apex not in f}
            if len(part) == 1:
                row.extend(part)
                continue
            assert 0 < h < len(order)-1
            entry = (bases[j] & bases[order[h-1]]) | {apex}
            exit_face = (bases[j] & bases[order[h+1]]) | {apex}
            if j == site:
                # The same exterior ports work on the original group with
                # the U-cell omitted, and on the formal replacement group.
                transit(part - {U | {apex}}, entry, exit_face)
                part = (part - set(old)) | new
            row.extend(transit(part, entry, exit_face))
        assert len(row) == len(set(row)) and set(row) == (mesh - set(old)) | new
        assert all(len(a & b) == 3 for a, b in pairwise(row))
        strict = crosses(points, sorted(axis), sorted(seam))
        outcomes.append(strict)
        if strict:
            crossing(points, old, new)
            geom["verify_mesh"](points, boundary, [row])
        print(f"Apex {apex}, seed ports {sorted([46,other_port])}, "
              f"axis {sorted(axis)}, seam {sorted(seam)}, strict={strict}, "
              f"abstract path length {len(row)}.")
    assert outcomes == [False, True]


def fixed_apex():
    generic = run_path(str(HERE / "octahedral-port-flip.py"))
    generic["check"]()
    data = read("traceable-cover.json")
    src = read("traceable-boundary-example.json")
    points = read("traceable-cover-coordinates.json")
    bases = list(map(frozenset, src["facets"]))
    boundary = set(map(frozenset, data["facets"]))
    groups = [set() for f in bases]
    for f, j in zip(data["facets"], data["groups"]):
        groups[j].add(frozenset(f))
    seed = src["path"]
    successful_apices = set()
    flip_count = 0
    for site in sorted(src["cover"]):
        i = seed.index(site)
        left = bases[site] & bases[seed[i-1]]
        right = bases[site] & bases[seed[i+1]]
        (c,) = left & right
        a, b = sorted(bases[site] - {c})
        corners = sorted(bases[site])
        private = sorted(set().union(*groups[site]) - bases[site])
        permutation = [corners.index(v) for v in (a,b,c)]
        labels = [a,b,c] + [private[j] for j in permutation]
        labels += [private[3+j] for j in permutation] + [private[6]]
        mapping = dict(zip(generic["LABELS"], labels))
        apex = mapping["z"]
        def named(chars):
            return frozenset(mapping[v] for v in chars)
        assert {named(f) for f in generic["boundary"]()} == groups[site] | {bases[site]}
        original = {f | {apex} for f in boundary if apex not in f}
        legal = []
        for pair, common in [("ak","BCz"), ("bk","ACz"), ("ck","ABz")]:
            axis, seam = named(pair), named(common)
            before = [seam | {v} for v in sorted(axis)]
            after = {axis | (seam - {v}) for v in seam}
            assert set(before) <= original and not any(axis <= t for t in original)
            row = []
            for h, j in enumerate(seed):
                part = {f | {apex} for f in groups[j] if apex not in f}
                if j == site:
                    part = (part - set(before)) | after
                if len(part) == 1:
                    row.extend(part)
                else:
                    left = (bases[j] & bases[seed[h-1]]) | {apex}
                    right = (bases[j] & bases[seed[h+1]]) | {apex}
                    row.extend(transit(part,left,right))
            assert len(row) == len(set(row)) and set(row) == (original - set(before)) | after
            assert all(len(a & b) == 3 for a,b in pairwise(row))
            if crosses(points, sorted(axis), sorted(seam)):
                crossing(points, before, after)
                geom["verify_mesh"](points,boundary,[row])
                legal.append(sorted(axis))
        assert legal and apex not in successful_apices
        successful_apices.add(apex)
        flip_count += len(legal)
        if site == 42:
            assert apex == 148 and len(legal) == 3
            print(f"Fixed apex {apex}, seed contacts 46 and 45, valid integer axes {legal}, "
                  f"Hamiltonian path length {len(original) + 1}.")
    assert len(successful_apices) == 31
    print(f"{flip_count} strict flips across all 31 selected apices, each with a full verified path.")


if __name__ == "__main__":
    check()
    fixed_apex()
