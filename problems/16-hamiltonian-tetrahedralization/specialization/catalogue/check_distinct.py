"""Check triples of distinct valid facial-deletion certificates in catalogue order."""
import argparse
import gzip
import itertools
import runpy
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory

CATALOGUE = Path(__file__).resolve().parents[2] / "catalogue"
single_checker = runpy.run_path(str(CATALOGUE / "verify.py"))
COUNTS = single_checker["COUNTS"]
check_file = single_checker["check_file"]


def verify_triples(order, inputs, witness_dir, hashes):
    # Transpose three witnesses per record so each stream can be verified by
    # the original independent certificate checker against the entire census.
    with TemporaryDirectory(dir=witness_dir) as temporary:
        columns = [Path(temporary) / str(i) for i in range(3)]
        for col in columns:
            col.mkdir()
        with ExitStack() as handles:
            files = [handles.enter_context(gzip.open(
                col / f"certs{order}.txt.gz", "wt", compresslevel=1)) for col in columns]
            rows = handles.enter_context((witness_dir / f"three{order}.txt").open())
            for graph_index in range(COUNTS[order]):
                group = list(itertools.islice(rows, 3))
                faces = set()
                for row, output in zip(group, files):
                    n, k, *vertices = map(int, row.split())
                    faces.add(frozenset(vertices[:k]))
                    output.write(row)
                if len(faces) != 3:
                    raise ValueError(f"order {order}, record {graph_index + 1}: repeated or missing face")
            if rows.read():
                raise ValueError("unexpected trailing record")
        for column in columns:
            check_file(order, inputs, column, hashes)
        print(f"{COUNTS[order]} graphs each have three distinct good faces", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("witness_dir", type=Path)
    parser.add_argument("orders", type=int, nargs="*")
    args = parser.parse_args()
    hashes = {name: digest for digest, name in
              (line.split() for line in (CATALOGUE / "inputs.sha256").read_text().splitlines())}
    for n in args.orders or sorted(COUNTS):
        verify_triples(n, args.inputs, args.witness_dir, hashes)
