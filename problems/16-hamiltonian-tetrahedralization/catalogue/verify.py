"""Verify facial-deletion Hamilton paths against McKay's planar_code inputs."""
import gzip
import hashlib
import sys
from pathlib import Path

COUNTS = {38: 6, 40: 37, 42: 277, 44: 1732, 46: 11204, 48: 70614}
HERE = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def check_file(n, input_dir, cert_dir, hashes):
    name = f"nonham{n}m4.pc"
    data = (input_dir / name).read_bytes()
    check(hashlib.sha256(data).hexdigest() == hashes[name], "unexpected catalogue digest")
    header = b">>planar_code<<"
    check(data.startswith(header), "invalid header")
    record = 1 + 4 * n
    count = COUNTS[n]
    check(len(data) == len(header) + count * record, "unexpected catalogue length")
    with gzip.open(cert_dir / f"certs{n}.txt.gz", "rt") as certs:
        for index in range(count):
            offset = len(header) + index * record
            check(data[offset] == n, "wrong graph order")
            neighbors = {}
            for v in range(1, n + 1):
                row = offset + 1 + (v - 1) * 4
                check(data[row + 3] == 0, "wrong row terminator")
                neighbors[v] = list(data[row:row + 3])

            order, k, *vertices = map(int, certs.readline().split())
            check(order == n and 3 <= k < n, "invalid certificate header")
            check(sorted(vertices) == list(range(1, n + 1)), "invalid partition")
            face, path = vertices[:k], vertices[k:]
            for i, v in enumerate(face):
                rotation = neighbors[v]
                arrival = rotation.index(face[i - 1])
                check(rotation[(arrival + 1) % 3] == face[(i + 1) % k],
                      f"nonfacial turn in graph {index + 1} at {v}")
            for u, v in zip(path, path[1:]):
                check(v in neighbors[u], f"nonedge in graph {index + 1}")
        check(certs.read() == "", "extra certificates")
    print(f"{n} vertices: {count} verified")


if __name__ == "__main__":
    hashes = {name: digest for digest, name in
              (row.split() for row in (HERE / "inputs.sha256").read_text().splitlines())}
    for order in map(int, sys.argv[3:] or COUNTS):
        check_file(order, Path(sys.argv[1]), Path(sys.argv[2]), hashes)
