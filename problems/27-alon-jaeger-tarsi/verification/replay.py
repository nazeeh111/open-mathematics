"""Replay the independent checks without downloading or executing any paper files."""

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TESTS = (
    "spaces",
    "parameters",
    "algebra",
    "lift",
    "fields",
    "reductions",
    "dense",
    "five",
    "surplus",
    "powers",
    "dual",
    "copies",
    "interpolation",
    "span",
    "trace",
    "counts",
    "four",
    "hull",
    "graph_fields",
    "graph",
    "scope",
    "eight",
    "cubic",
    "columns",
    "elementary",
    "shapes",
    "gap",
    "odd",
    "second",
)


def run(test):
    if test not in TESTS:
        raise ValueError(test)
    # Each computation has a clean interpreter. Keep assertions on even if
    # the parent environment has PYTHONOPTIMIZE set.
    driver = (
        "import runpy,sys; "
        "sys.path.insert(0,sys.argv[1]); "
        "runpy.run_path(sys.argv[2],run_name='__main__')"
    )
    args = [
        sys.executable,
        "-IB",
        "-c",
        driver,
        str(ROOT),
        str(ROOT / f"check_{test}.py"),
    ]
    return subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE).stdout


def compare(expected, actual):
    if expected.splitlines() != actual.splitlines():
        raise ArithmeticError("results differ from transcript")


def main():
    results = []
    for test in TESTS:
        print("Checking", test, flush=True)
        row = run(test)
        results.append(f"[{test}]\n{row}")
        print(row, end="", flush=True)
    compare((ROOT / "expected.txt").read_text(), "".join(results))
    print(f"All {len(TESTS)} comparisons passed.")


if __name__ == "__main__":
    main()
