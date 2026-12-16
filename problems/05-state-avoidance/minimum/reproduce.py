"""Build and run the finite checks outside the source directory."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def run(*cmd, capture=False):
    return subprocess.run(cmd, cwd=ROOT, check=True, stdout=subprocess.PIPE if capture else None).stdout


def compare(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name} differs from the stored evidence")
    print(f"Matched {name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scalar", action="store_true", help="also run the slower scalar enumeration")
    parser.add_argument("--compiler", default="c++", help="C++17 compiler executable")
    args = parser.parse_args()
    run(sys.executable, "-ISBO", "check.py")
    run(sys.executable, "-ISBO", "word.py", "--catalog")
    with TemporaryDirectory(prefix="avoidance-") as build:
        def compile_one(name):
            exe = Path(build) / name
            run(args.compiler, "-std=c++17", "-O3", "-Wall", "-Wextra", "-pedantic",
                name + ".cpp", "-o", exe)
            return exe

        small = run(compile_one("small"), capture=True)
        search = compile_one("search")
        counts = run(search, capture=True)
        compare(small + counts, (ROOT / "counts.txt").read_bytes(), "finite counts")
        expected = (ROOT / "shortest.txt").read_bytes().splitlines()
        compare(sorted(run(search, "--words", capture=True).splitlines()), expected, "all exponent lists")
        if args.scalar:
            other = run(compile_one("scalar"), capture=True)
            compare(sorted(other.splitlines()), expected, "all lists from scalar enumeration")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Verification failed: {exc}") from exc
