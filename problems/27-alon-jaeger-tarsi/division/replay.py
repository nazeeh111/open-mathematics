"""Compile and replay the order-27 computations, including the matrix checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SIZES = {
    "profiles": 1, "matrix": 2, "extend": 1, "exchange": 5,
    "relations": 8, "sixline": 10, "triples": 1, "doubles": 1,
    "polarize": 9, "multiply": 31,
}


def tables():
    rows = (ROOT / "tables.txt").read_text().splitlines()
    result = {}
    for name, n in SIZES.items():
        if len(rows) <= n or rows[0] != f"[{name}]":
            raise ValueError(name)
        result[name] = rows[1:n+1]
        if not all(result[name]):
            raise ValueError(name)
        rows = rows[n+1:]
    if rows:
        raise ValueError(rows)
    return result


def check(name, observed):
    if observed.splitlines() != tables()[name]:
        raise ArithmeticError((name, observed))


def run(name, dest):
    if name in ("profiles", "matrix"):
        commands = [[sys.executable, "-IB", str(ROOT / (name + ".py"))]]
    else:
        exe = str(dest / name)
        subprocess.run(
            ["c++", "-std=c++17", "-Wall", "-Wextra", "-pedantic", "-O3",
             str(ROOT / (name + ".cpp")), "-o", exe],
            check=True,
        )
        commands = [[exe, "13"], [exe, "14"]] if name == "polarize" else [[exe]]
    return "".join(
        subprocess.run(cmd, stdout=subprocess.PIPE, text=True, check=True).stdout
        for cmd in commands
    )


def main():
    tables()
    with TemporaryDirectory() as tmp:
        for name in SIZES:
            print("Checking", name, flush=True)
            observed = run(name, Path(tmp))
            print(observed, end="", flush=True)
            check(name, observed)
    print("All ten checks passed.")


if __name__ == "__main__":
    main()
