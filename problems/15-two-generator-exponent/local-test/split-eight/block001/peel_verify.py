"""Independently check a field separator against a prefix of the focused stream."""

import argparse
import struct


def word(data):
    return struct.unpack("<I", data.read(4))[0]


def multiply(a, b):
    # Multiply polynomials over GF(2) and reduce by x²+x+1.
    c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return c ^ (7 if c & 4 else 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sample")
    parser.add_argument("count", type=int)
    parser.add_argument("separator")
    args = parser.parse_args()

    with open(args.sample, "rb") as data, open(args.separator) as certificate:
        if data.read(8) != b"F4ROWS01":
            raise ValueError("invalid input header")
        columns = word(data)
        dual = bytearray(columns)
        for line in certificate:
            j, a = map(int, line.split())
            if not 0 <= j < columns or not 1 <= a <= 3 or dual[j]:
                raise ValueError("invalid separator term")
            dual[j] = a
        for i in range(args.count + 1):
            result = 0
            size = word(data)
            for x in struct.unpack(f"<{size}I", data.read(4 * size)):
                result ^= multiply(x & 3, dual[x >> 2])
            if result != (i == 0):
                raise ValueError(f"separator fails at input row {i}")
    print(f"Verified target pairing 1 and {args.count} zero sample pairings.")


if __name__ == "__main__":
    main()
