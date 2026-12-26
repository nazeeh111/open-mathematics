"""Negative tests for the scalar certificates. Use temporary inputs only."""

import sys
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory


def reject(label, method):
    try:
        method()
    except (ArithmeticError, ValueError, AssertionError):
        print("Rejected", label)
        return
    raise AssertionError("missed " + label)


def main(base, lib):
    d = run_path(str(base / "squares.py"))["decompose"]
    c = run_path(str(base / "cube.py"))["coeff"]
    tests = run_path(str(base / "count.py"))
    ranges = tests["read"](base / "bounds.txt")
    tests["match"](ranges, lib)
    assert len(list(d(base))) == 12
    with TemporaryDirectory() as tmp:
        home = Path(tmp)
        inp = (base / "squares.txt").read_text().splitlines()

        def change(lines):
            (home / "squares.txt").write_text("\n".join(lines) + "\n")
            list(d(home))

        reject("missing polynomial", lambda: change(inp[:-1]))
        reject("duplicate polynomial", lambda: change([inp[1]] + inp[1:]))
        first = inp[0].split()
        first[3] = str(2 * int(first[2]))
        reject("negative remainder", lambda: change([" ".join(first)] + inp[1:]))
        reject(
            "altered budget", lambda: tests["match"]([(5, 5, 5899)] + ranges[1:], lib)
        )
        reject("missing last interval", lambda: tests["match"](ranges[:-1], lib))

        def test_cube(low, **opts):
            deg = (3, 5, 7) if low else (3, 2, 7)
            co = c(low, **opts).bern(deg)
            if min(co.values()) < 0:
                raise ArithmeticError("failed coefficient")

        for low, label in [(True, "low"), (False, "high")]:
            test_cube(low)
            reject(
                "reduced fixed coefficient " + label,
                lambda low=low: test_cube(low, hd=F(53, 1000)),
            )
            reject(
                "reduced linear coefficient " + label,
                lambda low=low: test_cube(low, base=F(42, 1000)),
            )
        print("All nine controls passed")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Run python3 -I -B controls.py [lean/Prophet58]")
    here = Path(__file__).resolve().parent
    main(here, Path(sys.argv[1]) if len(sys.argv) == 2 else here / "lean" / "Prophet58")
