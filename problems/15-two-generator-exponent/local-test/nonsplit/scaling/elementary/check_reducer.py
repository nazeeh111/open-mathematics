"""Small RREF controls; exercises incomplete panels, dependent rows and all widths."""

import argparse
from pathlib import Path
from random import Random
import struct, subprocess
from close import insert, read_data, total, bits


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("reducer", type=Path)
    ap.add_argument("scratch", type=Path)
    args = ap.parse_args()
    r = Random(229)
    for ix, n in enumerate((1, 5, 7, 8, 9, 33, 64, 65, 148, 193)):
        m = r.randrange(2, n + 9)
        order = list(range(n))
        r.shuffle(order)
        chosen = order[: 1 + n // 2]
        rows = [sum(1 << j for j in chosen if r.randrange(2)) for _ in range(m)]
        piv = {}
        for v in rows:
            insert(piv, v)
        src = args.scratch / "control-seed.bin"
        out = args.scratch / "control-project.bin"
        src.write_bytes(
            struct.pack("<II", n, m)
            + b"".join(v.to_bytes(8 * ((n + 63) // 64), "little") for v in rows)
        )
        subprocess.run(
            [str(args.reducer.resolve()), str(src), str(out)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        d, p = read_data(out.read_bytes(), True)
        assert n - d == len(piv)
        assert all(not total(p[j] for j in bits(v)) for v in rows)
        assert {1 << j for j in range(d)} <= set(p)
    print("Ten reference Gaussian-elimination and projection checks passed.")


if __name__ == "__main__":
    main()
