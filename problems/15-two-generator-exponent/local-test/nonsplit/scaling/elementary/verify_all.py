"""Export independently reconstructed positive-edge coefficients to the full verifier."""

import argparse
from pathlib import Path
import struct, subprocess, zlib
from close import read_data
from scan import Basis


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("checker", type=Path)
    args = ap.parse_args()
    B = Basis()
    d, p = read_data(
        zlib.decompress(Path(__file__).with_name("quotient.z").read_bytes()), False
    )
    assert {1 << i for i in range(d)} <= set(p)
    a = [0] * (3 * len(B.group))
    for edge, v in zip(B.chords, p):
        a[edge] = v
    # Complete labels on the deleted polygon edges from the zero face boundary.
    for edge in B.omit:
        i, j = divmod(edge, 3)
        nxt = B.next[i][j]
        while nxt != i:
            a[edge] ^= a[3 * nxt + j]
            nxt = B.next[nxt][j]
    mask = (1 << 64) - 1
    data = bytearray(struct.pack("<II", len(B.group), d))
    for i, (v, h) in enumerate(B.group):
        co = [z for x in a[3 * i : 3 * i + 3] for z in (x & mask, x >> 64)]
        data.extend(struct.pack("<2B3H6Q", v, h, *B.next[i], *co))
    subprocess.run([str(args.checker.resolve())], input=data, check=True)


if __name__ == "__main__":
    main()
