"""Confirm that the exact shard sequence replayed has full labelled mass."""
import gzip
import subprocess as sp
import sys
from pathlib import Path
from pool import HERE, data, batch, compile_cpp, digest, getroot, write_atomic

EXPECTED = "46241849a34d889970db403d72e275b54f66eea346d21b66e0659e8673d16fd1"
CATALOGUE = HERE / "../../checks/catalogue.cpp"


def mass(root, last):
    if digest(data) != EXPECTED:
        raise ValueError("input hash")
    dest = root / ("catalogue-" + digest(CATALOGUE)[:16])
    dest.mkdir(exist_ok=True)
    exe = compile_cpp(CATALOGUE, dest)
    selected = {}
    for p in batch(root, 6, last):
        selected.setdefault(int(p.stem.split("-")[0]), []).append(p)
    # Reconstruct each entire order from the exact inputs replayed, in order.
    with gzip.open(data, "rb") as source:
        plain = source.read().splitlines(keepends=True)
    for n in range(6, last + 1):
        files = selected[n]
        x = b"".join(p.read_bytes() for p in files)
        if x != b"".join(r for r in plain if r[0] == 63 + n):
            raise ValueError("shard drift")
        tag = (" ".join(map(digest, files)) + " " + digest(exe)).encode()
        record = dest / (str(n) + ".ok")
        if not record.exists() or record.read_bytes().splitlines()[0] != tag:
            out = sp.run([exe,str(n),str(n)], input=x, check=True, stdout=sp.PIPE).stdout
            write_atomic(record, tag + b"\n" + out)
        print(record.read_text().splitlines()[-1],flush=True)


if __name__ == "__main__":
    mass(getroot(sys.argv[1]), int(sys.argv[2]))
