"""A successful q-cone cannot survive degree-five insertion with its exterior frozen."""

import sys
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
base = run_path(str(Path(__file__).with_name("verify.py")))
geometry = run_path(str(root / "two-plane-join.py"))
enumerator = geometry["oracle"]
points = {**base["VERTICES"], "t": (12, 21, 12), "w": (34, 11, 12)}
fixed = ("12qh", "234q", "01qt", "04qt", "1qtw")
old_path = ["12qh", "012q", "023q", "234q", "034q", "04qt", "01qt", "1qtw"]


def hull(keys):
    return {
        frozenset(keys[i] for i in f)
        for f in geometry["supports"]([points[k] for k in keys])
    }


def checked_path(keys, path):
    geometry["verify"](
        [points[k] for k in keys], [tuple(keys.index(v) for v in cell) for cell in path]
    )


def check():
    labels = tuple(points)
    old = tuple(v for v in labels if v != "x")
    for keys in (old, labels):
        fs = hull(keys)
        assert all(len(f) == 3 for f in fs) and set().union(*fs) == set(keys)
        assert all(
            base["orient"](*(points[v] for v in t)) for t in combinations(keys, 4)
        )
        core = tuple(k for k in keys if k not in "tw")
        with_t = core + ("t",)
        assert hull(core) - hull(with_t) == {frozenset("014"), frozenset("14q")}
        assert hull(with_t) - fs == {frozenset("1qt")}
    assert hull(old) - hull(labels) == set(map(frozenset, ("012", "023", "034")))
    assert set().union(*(f for f in hull(labels) if "x" in f)) - {"x"} == set("01234")
    assert all("q" in t for t in old_path)
    apex = frozenset("q")

    def unique_cone(keys):
        return {face | apex for face in hull(keys) if "q" not in face}

    assert set(map(frozenset, old_path)) == unique_cone(old)
    full_cone = unique_cone(labels)
    assert len(full_cone) == 10 and set(map(frozenset, fixed)) <= full_cone
    assert enumerator["path_in_dual"](list(full_cone)) is None
    checked_path(old, old_path)

    tets, compat, interior, incidence = enumerator["complex_data"](
        [points[k] for k in labels]
    )
    cells = [frozenset(labels[v] for v in t) for t in tets]
    prescribed = tuple(cells.index(frozenset(t)) for t in fixed)

    def complete(frozen):
        # Exactly the face-completion recursion of obstruction/enumerate.py,
        # seeded by the prescribed pairwise-compatible simplices.
        assert all(y in compat[x] for x, y in combinations(frozen, 2))

        def extend(chosen, available, exposed):
            if not exposed:
                yield [cells[i] for i in chosen]
                return
            options = min((available & incidence[f] for f in sorted(exposed)), key=len)
            for j in sorted(options):
                yield from extend(
                    chosen + (j,), available & compat[j], exposed ^ interior[j]
                )

        available = set.intersection(*(compat[j] for j in frozen))
        exposed = reduce(xor, (interior[j] for j in frozen), set())
        yield from extend(frozen, available, exposed)

    filled = list(complete(prescribed))
    assert len(filled) == len({frozenset(mesh) for mesh in filled}) == 8
    assert all(enumerator["path_in_dual"](mesh) is None for mesh in filled)
    print("The smaller hull has an 8-cell Hamiltonian q-cone.")
    print(
        "All eight fillings that retain its five exterior cells fail with free endpoints."
    )
    marked_path = [
        "12hq",
        "012q",
        "012x",
        "023x",
        "034x",
        "0234",
        "024q",
        "04qt",
        "01qt",
        "1qtw",
    ]
    checked_path(labels, marked_path)
    kept = set(map(frozenset, fixed)) & set(map(frozenset, marked_path))
    assert set(map(frozenset, fixed)) - kept == {frozenset("234q")}
    left, right = frozenset("q2h"), frozenset("qtw")
    assert left & right == {"q"} and {left, right} <= hull(labels) & hull(old)
    for traversal in (old_path, marked_path):
        assert left <= set(traversal[0]) and right <= set(traversal[-1])
    print("Marked minimum loss at q2h and qtw: 1 exterior cell (234q).")
    print("Marked Hamiltonian witness:", " ".join(marked_path))
    counts = []
    for omit in prescribed:
        retained = tuple(j for j in prescribed if j != omit)
        exact = [m for m in complete(retained) if cells[omit] not in m]
        counts.append((len(exact), sum(enumerator["path_in_dual"](m) is not None for m in exact)))
    assert counts == [(23,21),(5,2),(0,0),(12,7),(0,0)]
    print("Exactly four retained: 30 Hamiltonian meshes in 40 completions.")
    forward = "12hq 12qx 23qx 234q 34qx 04qx 01qx 014q 014t 14qt 1qtw".split()
    checked_path(labels, forward)
    assert left <= set(forward[0]) and right <= set(forward[-1])
    qcone = {f | {"q"} for f in hull(labels) if "q" not in f}
    placed = set(map(frozenset, old_path + ["012x","023x","034x"]))
    for start, end, removed, added in [
        (qcone, forward, ["01qt","04qt"], ["014q","014t","14qt"]),
        (placed, marked_path, ["023q","034q","234q"], ["0234","024q"]),
    ]:
        result = set(map(frozenset,end))
        assert start-result == set(map(frozenset,removed))
        assert result-start == set(map(frozenset,added))


if __name__ == "__main__":
    check()
