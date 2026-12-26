"""Compile the six C++17 programs, run them and compare all output rows."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SIZES = {"lines": 2, "eleven": 2, "space": 1, "extension": 1, "heights": 3, "ranks": 7}


def tables():
    data = (ROOT / "tables.txt").read_text().splitlines()
    expected = {}
    for name, n in SIZES.items():
        if len(data) <= n or data[0] != name:
            raise ValueError(name)
        expected[name] = [[int(t) for t in row.split()] for row in data[1 : n + 1]]
        if not all(expected[name]):
            raise ValueError(name)
        data = data[n + 1 :]
    if data:
        raise ValueError(data)
    return expected


def check(name, text):
    observed = [[int(t) for t in row.split()] for row in text.splitlines()]
    if observed != tables()[name]:
        raise ArithmeticError((name, observed))


def main():
    for name in ("profiles", "matrix"):
        subprocess.run([sys.executable, "-IB", str(ROOT / (name + ".py"))], check=True)
    with TemporaryDirectory() as d:
        for name in reversed(SIZES):
            print("Checking", name, flush=True)
            exe = str(Path(d) / name)
            subprocess.run(
                ["c++", "-std=c++17", "-O3", "-pedantic", "-Wall", "-Wextra",
                 str(ROOT / (name + ".cpp")), "-o", exe],
                check=True,
            )
            result = subprocess.run([exe], check=True, stdout=subprocess.PIPE, text=True)
            print(result.stdout, end="", flush=True)
            check(name, result.stdout)
    print("All six tables verified.")


if __name__ == "__main__":
    main()
