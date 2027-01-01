"""Physical lifts, facing edges, meridian products, and corruption tests."""

from collections import Counter
from itertools import pairwise
from pathlib import Path
from random import Random

import waste_kernel as wk
from transport_codec import loads, ordinary, setup
from transport_normal import search, word

import transport_assembly as asm
from replay_assembly import audit, grids, require, windmills


def spacings():
    count = 0
    for a in range(5, 50):
        for b in (a + 1, 2 * a + 1):
            P = a * b
            m = 2 * b + 1
            M = m * (a // 4)
            for r in (0, 1, b - 2):
                source = [i for i in range(b - 1) if i != r]
                for D in (P, P + 1, 2 * P, 2 * P + 1, P + M, P + M + m - 2, 5 * P - 1):
                    fine, coarse = asm.spacing(D, source, a, b)
                    require(fine[0] == coarse[0] == m + r and set(coarse) <= set(fine))
                    for lines, maxgap in ((fine, 4 * b), (coarse, M + m - 2)):
                        steps = [t - l - 1 for l, t in pairwise([-1, *lines, D])]
                        require(2 * b <= min(steps) <= max(steps) <= maxgap < P)
                    count += 1
    print("spacing tests", count, flush=True)


def special():
    require(asm.decode(6, 6, 2, 3, 6, b"") == ())
    require(not asm.verify(6, 6, 2, 3, 7, b""))
    require(not asm.verify(6, 6, 2, 3, 6, b"0"))
    require(not asm.verify(6, 6, 2, 3, True, b""))
    require(not asm.verify(6, 6, 2, 3, 6, bytearray()))
    require(not asm.verify(0, 6, 2, 3, 6, b""))
    big = (2**8192 + 1, 6, 2, 3, 1)
    require(asm.branch(*big) == "assembly" and not asm.verify(*big, b"0"))
    huge = wk.LARGE_WALL // 2
    w, h = 6 * huge**2 + 1, 6 * huge + 1
    long = (w, h, 2, 3, (w * h - 1) // 6)
    require(asm.branch(*long) == "marked lines" and not asm.verify(*long, b"0"))
    low = (5, 5, 2, 3, 4)
    seed = [(0, 0, 3, 2), (3, 0, 2, 3), (2, 3, 3, 2), (0, 2, 2, 3)]
    r = asm.encode(*low, grids(seed))
    require(asm.branch(*low) == "strands")
    audit(low, asm.decode(*low, r))
    require(not asm.verify(*low, r + b"\x00"))
    B = 2**4096
    X = (6 * B + 5, 5, 2, 3, 5 * B + 4)
    Z = wk.reduce_pallet(*X)
    require(asm.branch(*X) == "strands" and Z.core == wk.Instance(35, 5, 2, 3, 29))
    packed = grids(seed) + ((5, 0, 3, 2, 10, 1), (5, 2, 2, 3, 15, 1))
    data = asm.encode(*X, packed)
    out = asm.decode(*X, data)
    audit(X, out)
    print(
        "branches checked, lifted periods have",
        Z.periods.bit_length(),
        "bits,",
        len(out),
        "original grids",
        flush=True,
    )


def exceptional():
    # The last row contains five consecutive vacancies, at x=78..82.
    # All five candidate x residues tie. The selected separator x=78 ends in a vacancy.
    X = (95, 55, 5, 6, 174)
    G = [(0, 0, 6, 5, 13, 11), (78, 0, 5, 6, 1, 9), (83, 0, 6, 5, 2, 11)]
    audit(X, G)
    c = Counter()
    raw = asm.encode(*X, G, stats=c)
    out = asm.decode(*X, raw)
    audit(X, out)
    require(c["exceptional cells"] and c["fine vacancy cells"])
    print("adjacent vacancies", len(raw), "bytes", dict(c), flush=True)
    return X, raw


def loops(X, raw):
    board = wk.Instance(*X)
    fr = asm.Assembly(board, raw=raw).frame
    rng = Random(55)
    path = [(0, 0)]
    for _ in range(7):
        x, y = rng.randrange(X[0] + 1), rng.randrange(X[1] + 1)
        path.extend([(x, path[-1][1]), (x, y)])
    path.extend([(0, path[-1][1]), (0, 0)])
    walks = [path, path[::-1]]
    for x, y in sorted(fr.holes):
        q = [
            (0, 0),
            (x, 0),
            (x, y),
            (x, y + 1),
            (x + 1, y + 1),
            (x + 1, y),
            (x, y),
            (x, 0),
            (0, 0),
        ]
        walks.extend([q, q[::-1]])
    W, H, a, b, _ = X
    path0 = path
    for d in (a, b):
        N, _, _, _ = setup(W, H, a, b, d, fr.holes)
        net = loads(W, H, a, b, d, fr.holes, fr.data[d])
        db = search(net)
        for p in walks:
            path = [(4 * x, 4 * y) for x, y in p]
            value = ordinary(word(path, db, net, d, N), d, a * b // d, 0, 0)
            require(fr.reader.query(p)[d] == value, "meridian product", p)
    require(fr.reader.query(path0 + path0[::-1]) == {a: (), b: ()})
    return len(walks)


def corruption():
    # The six-cell gap in this small core exercises graph decoding near the wall.
    X = (6, 6, 2, 3, 5)
    T = [(x, y, 3, 2) for x in (0, 3) for y in (0, 2, 4) if (x, y) != (0, 0)]
    z = wk.Instance(*X)
    raw = asm.encode_core(*X, T)
    saved = asm.decode_core(*X, raw)
    audit(X, grids(saved))
    require(asm.decode_core(*X, raw[:-1]) is None)
    require(asm.decode_core(*X, raw + b"\x00") is None)
    require(asm.decode_core(*X, bytearray(raw)) is None)
    candidates = {0, 1, 9, 15, 18, 23, 27, 35, 44, 55, 80}
    rng = Random(392)
    candidates.update(rng.sample(range(8 * len(raw)), 70))
    candidates.update(range(8 * len(raw) - 14, 8 * len(raw)))
    c = Counter()
    for i in sorted(candidates):
        altered = bytearray(raw)
        altered[i // 8] ^= 128 >> (i % 8)
        out = asm.decode_core(*X, bytes(altered))
        if out is not None:
            audit(X, grids(out))
            require(wk.check_grids(z, grids(out)))
            c["physically valid"] += 1
        else:
            c["rejected"] += 1
    print("changed bits", sum(c.values()), dict(c), flush=True)


def main():
    spacings()
    special()
    X, raw = exceptional()
    probes = loops(X, raw)
    X, _ = windmills(8, 4, "SW")
    raw = bytes.fromhex(Path(__file__).with_name("assembly-140.hex").read_text("ascii"))
    probes += loops(X, raw)
    print("direct and telescoped loops in both groups", probes, flush=True)
    corruption()
    print("PASS")


if __name__ == "__main__":
    main()
