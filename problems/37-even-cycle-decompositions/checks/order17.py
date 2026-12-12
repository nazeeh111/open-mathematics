#!/usr/bin/env python3
"""Verify the 17-vertex proof, keeping only sorted parts until the last step."""
import argparse
import gzip
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
CLASSES = [(0, 1024)] + [(2**i, 2**(i+1)) for i in range(9, 3, -1)]
CLASSES += [(i, 16) for i in range(1, 16)]


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(file):
    h = sha256()
    with file.open("rb") as src:
        for buf in iter(lambda: src.read(1024 * 1024), b""):
            h.update(buf)
    return h.hexdigest()


def check_manifest():
    rows = (DATA / "order17.txt").read_text(encoding="ascii").splitlines()
    require(rows[0] == "part class rows graphs-sha256 proofs-sha256", "manifest header")
    require(len(rows) == len(CLASSES) + 1, "missing or extra class")
    for i, (r, m) in enumerate(CLASSES):
        name, spec, size, graphs, proof = rows[i+1].split()
        require(name == f"{i:04d}" and spec == f"{r}/{m}", "unexpected class")
        require(int(size) > 0, "empty class")
        yield name, spec, int(size), graphs, proof


def get_graphs(name, spec, count, expected, directory):
    # Optional cached GENERATOR OUTPUT. All graph checks are still performed.
    cache = os.environ.get("GRAPHS17")
    if cache:
        graphs = Path(cache).resolve() / (name + ".g6")
    else:
        graphs = directory / "graphs"
        with graphs.open("wb") as target:
            subprocess.run([os.environ.get("GENQUARTICG", "genquarticg"),
                            "17", spec], stdout=target, check=True)
    require(graphs.stat().st_size == 25 * count, f"graph byte count in {name}")
    require(digest(graphs) == expected, f"graph digest in {name}")
    return graphs


def get_proof(name, expected, directory):
    plain = directory / "proof"
    with gzip.open(DATA / ("odd-" + name + ".txt.gz"), "rb") as z:
        with plain.open("wb") as target:
            shutil.copyfileobj(z, target)
    require(digest(plain) == expected, f"proof digest in {name}")
    return plain


def check_part(reader, graphs, proof, output, size):
    with graphs.open("rb") as source:
        subprocess.run([reader, "--part", proof, output], stdin=source, check=True)
    require(output.stat().st_size == 32 * size, "inconsistent intermediate length")
    return digest(output)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reader", type=Path, help="compiled odd-replay program")
    ap.add_argument("directory", type=Path, help="writable scratch directory")
    ap.add_argument("--sample", action="store_true", help="check four rows only")
    args = ap.parse_args()
    reader = args.reader.resolve(strict=True)
    directory = args.directory.resolve(strict=True)
    if args.sample:
        check_part(reader, DATA / "samples17.g6", DATA / "samples17.txt",
                   directory / "sample17", 4)
        print("Only the four control rows were checked.")
        return
    files = {}
    for name, spec, size, graph_hash, proof_hash in check_manifest():
        print(f"Order 17, part {name}, residue class {spec}", flush=True)
        graphs = get_graphs(name, spec, size, graph_hash, directory)
        proof = get_proof(name, proof_hash, directory)
        output = directory / ("part-" + name)
        files[output] = check_part(reader, graphs, proof, output, size)
    # A part file alone is not evidence. Use the unchanged outputs of the
    # successful checks above and include every part in the comparison.
    for p, expected in files.items():
        require(digest(p) == expected, "intermediate file changed")
    result = subprocess.run([reader, "--merge", *files], check=True,
                            stdout=subprocess.PIPE)
    print(result.stdout.decode("ascii"), end="")
    require(result.stdout == (DATA / "odd.txt").read_bytes(), "unexpected total")


if __name__ == "__main__":
    main()
