"""Verify the 48-term rational 4x4 scheme and catch two failing inputs.

Run from the repository root (standard library only):

    python examples/rational_4x4_scheme_check.py

Uses problems/26-rational-matrix-multiplication/verify.py to check a candidate
bilinear scheme against 4x4 matrix multiplication at all 4096 coefficients in
exact rational arithmetic. Problem 26 is partial: the unrestricted 47-product
question remains open, and a pass here checks only that the supplied scheme
matches the multiplication tensor, not a rank bound.

Copies baseline48.json into a temporary directory and runs three checks:
1. baseline with --max-terms 48 (accepted),
2. baseline under the default 47-term limit (rejected), and
3. a copy with one nonzero output coefficient zeroed (rejected).

Writes the three outcomes to scheme_checks.csv and reads them back.
"""

from __future__ import annotations

import csv
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROBLEM = ROOT / "problems" / "26-rational-matrix-multiplication"
VERIFIER = PROBLEM / "verify.py"
BASELINE = PROBLEM / "baseline48.json"


def run_verify(scheme: Path, extra: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(VERIFIER), str(scheme), *extra],
        check=False,
        text=True,
        capture_output=True,
    )


def error_line(proc: subprocess.CompletedProcess[str]) -> str:
    for line in reversed(proc.stderr.splitlines()):
        if line.startswith("ValueError:"):
            return line
    return proc.stderr.strip().splitlines()[-1] if proc.stderr.strip() else ""


def main() -> int:
    if not VERIFIER.is_file() or not BASELINE.is_file():
        raise SystemExit("run this from a checkout that contains problems/26-rational-matrix-multiplication")

    baseline = json.loads(BASELINE.read_text())
    if not isinstance(baseline, list) or len(baseline) != 48:
        raise SystemExit(f"expected 48 baseline terms, found {type(baseline).__name__}")

    with tempfile.TemporaryDirectory(prefix="rational-4x4-") as directory:
        root = Path(directory)
        copied = root / "baseline48.json"
        copied.write_text(json.dumps(baseline))

        edited = json.loads(json.dumps(baseline))
        changed = None
        for index, entry in enumerate(edited[0][2]):
            if entry not in (0, "0"):
                edited[0][2][index] = 0
                changed = (index, entry)
                break
        if changed is None:
            raise SystemExit("baseline output vector had no nonzero entry to edit")
        corrupt = root / "edited_coefficient.json"
        corrupt.write_text(json.dumps(edited))

        accepted = run_verify(copied, ["--max-terms", "48"])
        limited = run_verify(copied, [])
        mismatch = run_verify(corrupt, ["--max-terms", "48"])

        rows = [
            {
                "check": "baseline with max-terms 48",
                "exit": str(accepted.returncode),
                "detail": accepted.stdout.strip(),
            },
            {
                "check": "baseline with default max-terms 47",
                "exit": str(limited.returncode),
                "detail": error_line(limited),
            },
            {
                "check": "one output coefficient set to 0",
                "exit": str(mismatch.returncode),
                "detail": error_line(mismatch),
            },
        ]

        if accepted.returncode != 0 or accepted.stdout.strip() != "48 terms verified exactly at all 4096 coefficients.":
            raise SystemExit(f"baseline was not accepted: {rows[0]}")
        if limited.returncode == 0 or "at most 47 terms" not in rows[1]["detail"]:
            raise SystemExit(f"default term limit did not reject the 48-term baseline: {rows[1]}")
        if mismatch.returncode == 0 or "Coefficient" not in rows[2]["detail"]:
            raise SystemExit(f"edited coefficient was not rejected: {rows[2]}")

        summary = root / "scheme_checks.csv"
        with summary.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=["check", "exit", "detail"])
            writer.writeheader()
            writer.writerows(rows)
        with summary.open(newline="") as handle:
            read_back = list(csv.DictReader(handle))
        if read_back != rows:
            raise SystemExit("CSV readback did not match the written rows")

        print("Rational 4x4 scheme check")
        print(f"baseline terms: {len(baseline)}")
        print(f"edited output entry: index {changed[0]}, original value {changed[1]}")
        for row in rows:
            print(f"{row['check']}: exit {row['exit']}; {row['detail']}")
        print(f"csv rows read back: {len(read_back)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
