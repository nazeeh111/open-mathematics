"""Replay the 31 triangle-free quartic coordinate certificates in Lean 4.19."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ORDER = 13
COUNT = 31


def read_records(path):
    records = path.read_text().splitlines()
    if len(records) != COUNT:
        raise ValueError(f"Expected {COUNT} graph records, found {len(records)}")

    graphs = set()
    for identifier, line in enumerate(records):
        record = json.loads(line)
        coordinates = record["points"]
        if len(coordinates) != ORDER or any(
            len(point) != 2 or any(type(value) is not int for value in point)
            for point in coordinates
        ):
            raise ValueError(f"Invalid integer coordinates in record {identifier}")

        neighbors = [set() for _ in range(ORDER)]
        for u, v in record["edges"]:
            if (
                type(u) is not int
                or type(v) is not int
                or not 0 <= u < ORDER
                or not 0 <= v < ORDER
                or u == v
                or v in neighbors[u]
            ):
                raise ValueError(f"Invalid edge {(u, v)} in record {identifier}")
            neighbors[u].add(v)
            neighbors[v].add(u)
        if any(len(row) != 4 for row in neighbors):
            raise ValueError(f"Record {identifier} is not quartic")
        if any(w in neighbors[v] for row in neighbors for v, w in combinations(row, 2)):
            raise ValueError(f"Record {identifier} contains a triangle")
        edges = frozenset((u, v) for u, row in enumerate(neighbors) for v in row if u < v)
        if edges in graphs:
            raise ValueError(f"Duplicate labeled graph at record {identifier}")
        graphs.add(edges)
        yield list(map(tuple, coordinates)), sorted(edges)


def append_certificates(output, records):
    print("\nnamespace DegreeFourSlopes.ThirteenCoordinates", file=output)
    for identifier, (points, edges) in enumerate(records):
        print(f"def points{identifier} : List Point := {points}", file=output)
        print(f"def edges{identifier} : List Edge := {edges}", file=output)
        print(f"theorem valid{identifier} : valid points{identifier} edges{identifier} = true := "
              "by decide +kernel", file=output)
    cases = ", ".join(f"(points{i}, edges{i})" for i in range(COUNT))
    lemmas = ", ".join(f"valid{i}" for i in range(COUNT))
    print(f"def cases : List (List Point × List Edge) := [{cases}]", file=output)
    print("theorem certificates : cases.length = 31 ∧ "
          "cases.all (fun (points, edges) => valid points edges) = true := by",
          file=output)
    print(f"  simp [cases, {lemmas}]", file=output)
    print("#print axioms certificates", file=output)
    print("end DegreeFourSlopes.ThirteenCoordinates", file=output)


def main():
    here = Path(__file__).resolve().parent
    sources = here.parent / "lean"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=here / "thirteen-triangle-free.jsonl")
    parser.add_argument("--lean", default="lean", help="Lean 4.19 compiler executable")
    args = parser.parse_args()
    executable = str(Path(args.lean).resolve()) if "/" in args.lean else args.lean

    records = list(read_records(args.input))
    with TemporaryDirectory(prefix="triangle13-lean-") as directory:
        root = Path(directory)
        proof = root / "ThirteenTriangleFree.lean"
        (root / "lean-toolchain").write_text((sources / "lean-toolchain").read_text())
        with proof.open("w") as output:
            output.write((sources / "ThirteenCoordinates.lean").read_text())
            append_certificates(output, records)
        subprocess.run([executable, str(proof)], cwd=root, check=True)


if __name__ == "__main__":
    main()
