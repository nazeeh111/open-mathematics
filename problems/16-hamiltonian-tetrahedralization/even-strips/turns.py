"""One prescribed turn inside any strip, with arbitrary exterior lengths.

Run python3 -B turns.py, or pass the path to the ladders/ directory
from the cited version of the companion paper. Only verify.py and
masks.txt.gz are used there. The catalogue is read beside this file.
"""
import gzip
import importlib.util
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EVEN = ('01 02', '01 13', '23 02', '23 13', '01 H', '23 H', '02 V', '13 V')
ODD = ('02 V', '13 V', '12 H', '03 H', '02 03', '13 12', '02 12', '13 03')
EXPECTED = {(37, 43, '02 12'), (43, 47, '03 H'), (43, 47, '02 03'),
            (44, 48, '13 03'), (48, 49, '12 H'), (48, 49, '13 12')}
D = {(13, 20), (19, 24), (21, 26), (27, 28)}
EXTRA = (29, 34)


def exceptions(reader, s, i, j, code, holes):
    """Test the four forced strips, then use one even strip at cost zero."""
    assert s.key == (50, 11) and (i, j, code) in EXPECTED
    allowed = {e for e in s.edges if (holes | {i, j}).isdisjoint(e)}
    forced = set()
    for x in (4, 8, 10, 13):
        cycle = s.faces[x]
        assert len(cycle) == 5 and set(cycle).isdisjoint((i, j))
        assert all(v in holes or cycle[k-1] in holes for k, v in enumerate(cycle))
        link, = (e for e in allowed if not set(e).isdisjoint(cycle))
        forced.add(link)
    assert forced == D
    used = set().union(*D)
    possible = {e for e in allowed if e in D or used.isdisjoint(e)}
    assert EXTRA in possible and len(possible) in (23, 24)

    words = (22503802, 39526214, 39798586, 39798642, 56058234)
    c = reader.Cuts(s, list(words))
    assert c.parts == {(20, 26): 29, (21, 34): 2}
    assert c.one == 30
    table = c.exterior(i, j)
    a, b = code.split()
    good = table[a] | table[b]
    assert good & 2
    possible.remove(EXTRA)

    # For another choice of even link, use omissions 20 and 26.
    def free_visit(e, m):
        u, v = e
        if not c.cross[u, v] & m:
            return True  # separate rows or one row with the other omitted
        t, = (t for t in s.g[u] if t != v and c.cross[t, u] & m)
        w, = (w for w in s.g[v] if w != u and c.cross[w, v] & m)
        return any({t, u, v, w} <= set(ring) for ring in s.faces)

    for e in possible:
        assert any(free_visit(e, 1 << k) for k in reader.indices(good & 29))
    return len(possible) + 1


def replay(folder):
    spec = importlib.util.spec_from_file_location("ladder_reader", folder / "verify.py")
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    totals = Counter()
    special = set()
    with (HERE / "catalogue.txt").open() as inputs, gzip.open(
            folder / "masks.txt.gz", "rt") as masks:
        for line, row in zip(inputs, masks, strict=True):
            s = reader.Sphere(list(map(int, line.split())))
            n, label, *pool = map(int, row.split())
            assert s.key == (n, label)
            c = reader.Cuts(s, pool)
            for i, j in s.edges:
                choices = c.exterior(i, j)
                region = reader.encode((i, j))
                outside = [t for t in range(n) if t not in (i, j)]
                parts = c.parts
                empty = parts.get((), 0) | parts.get((i,), 0) | parts.get((j,), 0)
                one = {t: parts.get((t,), 0) | parts.get(reader.order(i, t), 0)
                       | parts.get(reader.order(j, t), 0) for t in outside}
                for code in sorted(set(EVEN) | set(ODD)):
                    a, b = code.split()
                    test = choices[a] | choices[b]
                    if test & empty:
                        step = 0
                    else:
                        holes = {t for t in outside if test & one[t]}
                        active = reader.encode(holes)
                        if c.universal(region, active):
                            step = 1
                        elif code in ODD:
                            special.add((i, j, code))
                            totals["even choices"] += exceptions(reader, s, i, j, code, holes)
                            step = 2
                        else:
                            pairs = [0]*n
                            for gone, z in parts.items():
                                if not (test & z):
                                    continue
                                omitted = set(gone) - {i, j}
                                if len(omitted) == 2:
                                    u, v = omitted
                                    pairs[u] |= 1 << v
                                    pairs[v] |= 1 << u
                            assert c.universal(region, active, pairs), (s.key, i, j, code)
                            step = 2
                    if code in EVEN:
                        totals["even", step] += 1
                    if code in ODD:
                        totals["odd", step] += 1
            totals["graphs"] += 1
    assert special == EXPECTED and totals["graphs"] == 207
    for parity in ("even", "odd"):
        counts = [totals[parity, j] for j in range(3)]
        assert sum(counts) == 123024
        print(parity, counts)
    assert totals["even choices"] == 140
    print("six exceptions, 140 choices of an even exterior strip")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B turns.py [path-to-ladders]")
    replay(Path(sys.argv[1]) if len(sys.argv) == 2 else HERE.parent / "ladders")
