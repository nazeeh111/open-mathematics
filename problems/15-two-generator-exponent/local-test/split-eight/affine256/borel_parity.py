"""Test prescribed semisimple outputs on an order-192 Borel affine subgroup."""

from pathlib import Path
import json
from affine import Basis, I, MUL, table, rank_two, add, row_from_orbits


def matrix_set():
    return sorted({a | (b << 2) | (MUL[a][a] << 6) for a in range(4) for b in range(4)})


def main():
    V = matrix_set()
    H = [h for h in V if rank_two(h)]
    U = [h for h in H if (h & 12) == 0]
    reps = [I]
    coset = {h: I for h in U}
    for h in H:
        if h not in coset:
            reps.append(h)
            for u in U:
                coset[table[h][u]] = h
    points = [(v, h) for v in V for h in reps]
    idx = {v: i for i, v in enumerate(points)}

    def row(tag, a, h, i, j):
        def cycle(i):
            v, k = points[i]
            out = []
            for t in range(4):
                out.append(idx[v, k])
                v, k = a ^ table[h][v], coset[table[h][k]]
            return out

        return row_from_orbits(tag, cycle(i), cycle(j), j)

    n = len(points)
    assert n == 64
    target = row("one", I, I, 0, 0)
    basis = Basis()
    for a in H:
        for i in range(n):
            basis.insert(add(target, row("one", a, I, i, i)), ("equal", a, I, i, i))
            for j in range(i):
                basis.insert(row("pair", a, I, j, i), ("goodpair", a, I, j, i))
    bad = [
        (a, h) for a in V for h in H if table[h][h] == I and (h != I or not rank_two(a))
    ]
    print(
        "points",
        n,
        "prescribed ranks",
        len(basis.units),
        len(basis.evens),
        "bad",
        len(bad),
        flush=True,
    )
    for a, h in bad:
        for i in range(n):
            specs = [(t, a, h, i, i) for t in ("one", "two")]
            specs.extend(("shear", a, h, i, j) for j in range(n))
            specs.extend(
                (t, a, h, i, j) for j in range(i + 1, n) for t in ("pair", "comm")
            )
            for s in specs:
                basis.insert(row(*s), s)
        cert = basis.certificate(target)
        if cert is not None:
            print(
                "target killed",
                len(cert),
                len(basis.units),
                len(basis.evens),
                flush=True,
            )
            Path(__file__).with_name("borel-parity.json").write_text(
                json.dumps(cert, separators=(",", ":")) + "\n"
            )
            return
    print("survives", len(basis.units), len(basis.evens), flush=True)
    dual = basis.separator(target, n)
    Path(__file__).with_name("borel-parity-dual.json").write_text(
        json.dumps(dual, separators=(",", ":")) + "\n"
    )


if __name__ == "__main__":
    main()
