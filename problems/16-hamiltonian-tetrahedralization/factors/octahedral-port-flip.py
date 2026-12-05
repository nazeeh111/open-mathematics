"""Three candidate flips for any realization of the stacked octahedral disk.

The octahedron has opposite pairs a,A; b,B; c,C. Cap abc is kept aside.
Stack x,y,z,k on Abc,aBc,abC,ABC. Pull at z and prescribe ac,bc ports.
"""

from itertools import combinations, pairwise, product

LABELS = "abcABCxyzk"


def canon(s):
    return "".join(sorted(s, key=LABELS.index))


def boundary():
    faces = {frozenset(t) for t in product("aA", "bB", "cC")}
    for f, v in [("Abc", "x"), ("aBc", "y"), ("abC", "z"), ("ABC", "k")]:
        face = frozenset(f)
        faces.remove(face)
        faces.update((face - {i}) | {v} for i in face)
    assert len(faces) == 16
    return faces


def transit(mesh):
    entry, exit_face = frozenset("acz"), frozenset("bcz")
    (first,) = (t for t in mesh if entry <= t)
    (last,) = (t for t in mesh if exit_face <= t)

    def grow(row, remaining):
        if row[-1] == last:
            return row if not remaining else None
        for t in sorted(remaining, key=canon):
            if len(t & row[-1]) == 3:
                route = grow(row + [t], remaining - {t})
                if route is not None:
                    return route
        return None

    route = grow([first], mesh - {first})
    assert route is not None and set(route) == mesh and len(route) == len(mesh)
    assert all(len(a & b) == 3 for a, b in pairwise(route))
    return route


def check():
    faces = boundary()
    old = {f | {"z"} for f in faces - {frozenset("abc")} if "z" not in f}
    assert len(old) == 12
    for axis, seam in [("ak", "BCz"), ("bk", "ACz"), ("ck", "ABz")]:
        shared = frozenset(seam)
        pair = {shared | {v} for v in axis}
        new = {frozenset(axis) | (shared - {v}) for v in shared}
        assert pair <= old and not any(set(axis) <= t for t in old)
        path = transit((old - pair) | new)
        assert len(path) == 13
        print(f"Axis {axis}, seam {seam}, ordered port path:", " ".join(map(canon, path)))


if __name__ == "__main__":
    check()
