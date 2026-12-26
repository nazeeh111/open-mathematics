"""Build each program, regenerate its inputs and compare the complete output."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SIZES = {"profiles": 7, "products": 4, "planes": 3, "choices": 6, "heights": 3, "fibres": 11}


def tables():
    rows = (ROOT / "tables.txt").read_text().splitlines()
    values = {}
    for name, n in SIZES.items():
        if len(rows) <= n or rows[0] != f"[{name}]":
            raise ValueError(name)
        values[name] = rows[1:n+1]
        rows = rows[n+1:]
    if rows:
        raise ValueError(rows)
    return values


def check(name, observed):
    if observed.splitlines() != tables()[name]:
        raise ArithmeticError((name, observed))


def run(name, target):
    source = ROOT / (name + ".py")
    if source.is_file():
        command = [sys.executable, "-IB", str(source)]
    else:
        exe = str(target / name)
        subprocess.run(["c++", "-std=c++17", "-Wall", "-Wextra", "-pedantic", "-O3",
                        str(ROOT / (name + ".cpp")), "-o", exe], check=True)
        command = [exe]
    return subprocess.run(command, stdout=subprocess.PIPE, text=True, check=True).stdout


def main():
    subprocess.run([sys.executable, "-IB", str(ROOT / "examples.py")], check=True)
    with TemporaryDirectory() as tmp:
        for name in SIZES:
            print("Checking", name, flush=True)
            output = run(name, Path(tmp))
            print(output, end="", flush=True)
            check(name, output)
    print("All six checks passed.")


if __name__ == "__main__":
    main()
