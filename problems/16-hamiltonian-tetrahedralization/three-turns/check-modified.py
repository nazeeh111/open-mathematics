"""Direct test of every formal single strict flip on the 42 expansions.
Run as python3 -B check-modified.py CATALOGUE EXECUTABLE after compiling
check-modified.cc as described in README.md.
"""
import json
import subprocess
import sys
from pathlib import Path


def main():
    _, catalogue, program = sys.argv
    here = Path(__file__).resolve().parent
    requests = [r + " 0" for r in (here / "empty.txt").read_text().splitlines()]
    for row in json.loads((here / "transitions.json").read_text()):
        values = [*row["key"], len(row["candidates"])]
        for pair in row["candidates"]:
            values.extend(pair)
        requests.append(" ".join(map(str, values)))
    subprocess.run([program, catalogue], input="\n".join(requests) + "\n",
                   text=True, check=True)


if __name__ == "__main__":
    main()
