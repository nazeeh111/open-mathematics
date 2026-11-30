#!/usr/bin/env python3
"""Build the fixed catalog from alphabet rows and saved search records."""

from pathlib import Path
import subprocess
import sys

PROBLEM = Path(__file__).resolve().parents[2]


def make_cases():
    yield "A5", 10, 4, ("baaed", "acdeb")
    yield "A7", 14, 6, ("facdcaa", "acdefgb")
    yield "singular7", 14, 6, ("fdbcdbg", "aagggfe")
    yield "control6", 11, 5, ("aaeeef", "fdbcdb")
    yield "control6-target", 12, 5, ("aaeeef", "fdbcdb")
    yield "control7", 12, 6, ("facfgde", "cafgedb")

    for line in (PROBLEM / "search/results.txt").read_text().splitlines():
        fields = line.split()
        if fields[0] == "witness" and fields[2] == "reference":
            m = int(fields[1])
            if 6 <= m <= 16:
                cap = m - 1 if m <= 12 else 3
                yield f"reference{m}", 2 * m, cap, tuple(fields[5:])

    for line in (PROBLEM / "search/exception.txt").read_text().splitlines():
        fields = line.split()
        if (fields[0] == "witness" and fields[2] == "exception-essential-three-edits"
                and fields[1] == "8"):
            yield "exception8-ternary", 16, 7, tuple(fields[5:])
        if fields[0] == "witness" and fields[2] == "exception-binary-two-edits":
            m = int(fields[1])
            if 8 <= m <= 10:
                yield f"exception{m}", 2 * m, m - 1, tuple(fields[5:])
    records = {}
    for line in (PROBLEM / "third/amalgamation/fiber-results.txt").read_text().splitlines():
        m, _, distance, _, _, *rows = line.split()
        m, distance = int(m), int(distance)
        if 7 <= m <= 12 and (m not in records or distance > records[m][0]):
            records[m] = (distance, tuple(rows))
    for m, (_, rows) in sorted(records.items()):
        yield f"fiber{m}", 2 * m, m - 1 if m < 12 else 3, rows

    for m in range(5, 13):
        states = "abcdefghijklmnop"[:m]
        rows = (states[1:] + states[0], states[:-1] + states[0])
        cap = m - 1 if m <= 9 else 2
        yield f"cerny{m}", 2 * m, cap, rows


if __name__ == "__main__":
    for name, threshold, cap, rows in make_cases():
        subprocess.run(
            [sys.argv[1], name, str(threshold), str(cap), "200000", *rows],
            check=True,
        )
