"""Rebuild the strip input for insertions.cpp.

The arm calculation follows polygon-blocks/emit.py. The single omissions
are the unclosed profiles in blue-forests/check.py. The two extra
opening tests are from blue-cacti/apertures.py. All three are in
open-mathematics at revision 52d968c4.
"""
from pathlib import Path
from sys import argv, path


def emit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    root = Path(__file__).resolve().parents[1]
    if len(argv) == 1:
        forest, cactus = root / "blue-forests", root / "blue-cacti"
    elif len(argv) == 3:
        forest, cactus = map(Path, argv[1:])
    else:
        raise SystemExit("Use emit.py [blue-forests blue-cacti]")
    path[:0] = [str(forest), str(cactus)]
    import profiles
    from tracks import SIX, minima, pack, pure, unpack
    from disks import Patch

    def strips(n):
        patch = Patch((n,), "strip")
        assert patch.table() == unpack(pure(n))
        covers = patch.alternatives(2)
        tests = {w: patch.hits(covers[w]) for w in SIX[1:]}
        candidates = [w for w, hits in tests.items() if hits]
        pending = [frozenset()]
        seen = set(pending)
        records = set()
        for obstruction in pending:
            absent = {
                w
                for w in candidates
                if all(obstruction & omissions for omissions in covers[w])
            }
            records.add(pack(set(SIX[1:]) - absent))
            for w in candidates:
                if w in absent:
                    continue
                for hit in tests[w]:
                    extension = obstruction | hit
                    if extension not in seen:
                        seen.add(extension)
                        if patch.possible(extension):
                            pending.append(extension)
        return minima(records)

    assert profiles.six == SIX
    print(*SIX[1:])
    for family in profiles.bases():
        print(len(family), *family)
    values = [strips(n) for n in range(3, 12)]
    assert list(map(len, values)) == [16, 31, 14, 9, 5, 2, 11, 7, 6]
    family = minima(v for row in values for v in row)
    assert len(family) == 33
    print(len(family), *family)
    short = strips(2)
    assert len(short) == 5
    print(len(short), *short)
    single = [pure(2)]
    for n in range(3, 12):
        patch = Patch((n,), "strip")
        options = patch.alternatives(1)
        single.append(pack(w for w in SIX[1:] if not patch.hits(options[w])))
        if n in (3, 4):
            word = "031245" if n == 3 else "0412"
            for i in (3, 5, 7):
                assert word in patch.table({i})
    assert [v.bit_count() for v in single] == [16, 21, 22, 28, 33, 34, 34, 31, 33, 34]
    print(len(single), *single)


if __name__ == "__main__":
    emit()
