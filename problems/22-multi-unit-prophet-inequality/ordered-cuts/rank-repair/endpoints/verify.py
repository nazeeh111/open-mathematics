"""Exact obstruction to mixing the first and last rejection ranks at N=9."""

from fractions import Fraction as Q
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
REPAIR = run_path(str(HERE.parent / "verify.py"))
CUTS = run_path(str(HERE.parents[1] / "finite-search/search.py"))
BETA = run_path(str(HERE.parents[2] / "extremal/beta-potentials/verify.py"))
ATOMS = ((Q(139, 1000), "10000100", Q(53, 100)),
         (Q(46, 100), "00000011", Q(47, 100)))
TARGET = Q(856, 1000)
GAP = Q("0.0119477423")


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    data = json.loads((HERE.parent / "certificate.json").read_text())
    lower, _ = BETA["bounds"]({"k": 2, "m": 7, "x": data["potential"]})
    rows = []
    for q, word in data["cuts"]:
        q = Q(q)
        constant, coefficients = CUTS["affine_cut"](2, 7, word, q)
        rows.append((lower * CUTS["benchmark"](2, 9, q) - constant, coefficients))
    box = REPAIR["coordinate_box"](rows, data["coordinate_multipliers"])
    if any(not 0 <= lo <= hi <= 1 for lo, hi in box):
        raise ValueError("invalid coordinate box")

    for rank in (0, 6):
        total = Q(0)
        coefficients = [Q(0)] * 14
        for q, word, weight in ATOMS:
            constant, terms = CUTS["affine_cut"](2, 6, word, q)
            multiplier = weight / CUTS["benchmark"](2, 8, q)
            total += multiplier * constant
            for index, coefficient in terms:
                row, column = divmod(index, 6)
                coefficients[7 * row + column + (column >= rank)] += multiplier * coefficient
        upper = total + sum(c * (hi if c >= 0 else lo) for c, (lo, hi) in zip(coefficients, box))
        if upper >= TARGET or lower - upper < GAP:
            raise ValueError("endpoint obstruction did not separate")
        print(f"Deletion rank {rank + 1}: upper {BETA['display'](upper, upward=True)}")
    print("Both endpoint ranks, and every mixture, lose at least 0.0119477423.")


if __name__ == "__main__":
    main()
