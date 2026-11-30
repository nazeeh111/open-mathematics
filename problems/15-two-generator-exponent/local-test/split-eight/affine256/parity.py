"""Test the global parity component on the embedded P/C3 orbit."""

from itertools import combinations, product
from pathlib import Path
import json
from affine import Basis, I, PRIME, affine_elements, rank_two, add
from local_cosets import model


def main():
    pts, row = model(3)
    target = row(("one", I, I, 0, 0))
    basis = Basis()
    bad = [(a, h) for a, h in affine_elements() if a in PRIME and h in PRIME]
    good = [a for a in PRIME if rank_two(a)]
    for a in good:
        for i in range(len(pts)):
            si = row(("one", a, I, i, i))
            basis.insert(add(si, target), ("equal", a, I, i, i))
            for j in range(i):
                basis.insert(row(("pair", a, I, j, i)), ("goodpair", a, I, j, i))
    print("global even ranks", len(basis.units), len(basis.evens), flush=True)
    for a, h in bad:
        for i in range(len(pts)):
            specs = [(t, a, h, i, i) for t in ("one", "two")]
            specs.extend(("shear", a, h, i, j) for j in range(len(pts)))
            specs.extend(
                (t, a, h, i, j)
                for j in range(i + 1, len(pts))
                for t in ("pair", "comm")
            )
            for s in specs:
                basis.insert(row(s), s)
        cert = basis.certificate(target)
        if cert is not None:
            print(
                "target killed",
                len(cert),
                len(basis.units),
                len(basis.evens),
                flush=True,
            )
            Path(__file__).with_name("parity.json").write_text(
                json.dumps(cert, separators=(",", ":")) + "\n"
            )
            return
    print("survives", len(basis.units), len(basis.evens))


if __name__ == "__main__":
    main()
