"""Replay the examples from source and verify the exact saved outputs."""
import argparse
from pathlib import Path
import difflib
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def compare(name, command, src=None):
    stream = None if src is None else (HERE/src).read_bytes()
    fresh = subprocess.run(command, cwd=HERE, input=stream,
                           stdout=subprocess.PIPE, check=True).stdout.decode()
    saved = (HERE/name).read_text()
    if fresh != saved:
        delta = difflib.unified_diff(saved.splitlines(True), fresh.splitlines(True),
                                     name, "regenerated")
        raise SystemExit("".join(delta))
    print("Matched", name, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also check Lean 4.33.1")
    args = parser.parse_args()
    for stem, expected, src in (
        ("windows", "windows-counts.txt", None),
        ("windows-walks", None, None),
        ("score-basin-W", "score-basin-W.txt", None),
        ("score-basin-harden-all", "score-basin-harden-all.txt",
         "score-basin-harden-check.txt")
    ):
        fd, name = tempfile.mkstemp(prefix=f"replay-{stem}-", dir=HERE)
        os.close(fd)
        exe = Path(name)
        try:
            subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                            "-Wall", "-Wextra", stem+".cpp", "-o", exe],
                           cwd=HERE, check=True)
            if expected is None:
                subprocess.run([exe], cwd=HERE, check=True)
            else:
                compare(expected, [exe], src)
        finally:
            exe.unlink(missing_ok=True)
    compare("windows-check.txt", [sys.executable, "-B", "windows-check.py"])
    subprocess.run([sys.executable, "-B", "windows-audit.py"], cwd=HERE, check=True)
    subprocess.run([sys.executable, "-B", "windows-scores.py"], cwd=HERE, check=True)
    if args.lean:
        file = "Windows.lean" if (HERE/"Windows.lean").is_file() else "lean/Windows.lean"
        compare("windows-axioms.txt", [os.environ.get("LEAN", "lean"), "-j2", file])


if __name__ == "__main__":
    main()
