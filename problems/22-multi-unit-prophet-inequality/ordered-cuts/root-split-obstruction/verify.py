"""Exact obstruction to separately calibrating the branches of the nine-draw dual."""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

CUTS = Path(__file__).resolve().parents[1]
ROOT = Q(511834, 10**6)
# Rows indexed by final edge, then the number of selections made. The b-th
# entry belongs to the cell reached after b rejections.
ROWS = {
    (0, 1): [146317, 303601, 455451, 610071, 732433, 822937],
    (0, 2): [2619, 14487, 41963, 91365, 163809, 329121],
    (1, 1): [235470, 451292, 629849, 764381, 857461, 917216, 953328],
}


def affine_payoff(ones):
    a = b = 0
    h, c = Q(0), Q(2)
    final = int(8 in ones)
    for time in range(9):
        chosen = int(time in ones)
        a += chosen
        b += 1 - chosen
        if a and b:
            weight = ROOT if time == 8 else Q(ROWS[final, a][b - 1], 10**6)
            h += chosen * weight
            c += 1 - chosen - weight
    return h, c


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    sep = run_path(str(CUTS / "separation.py"))
    benchmark = sep["capped_binomial"](9, 2)
    count = 0
    for ones in combinations(range(9), 2):
        assert sep["nonnegative_slack"](affine_payoff(ones), benchmark, Q("0.8716")), ones
        count += 1
    assert count == 36
    differences = [v - u for u, v in zip(ROWS[0, 1], ROWS[1, 1])]
    assert min(differences) > 0 and sum(differences) == 784859
    assert Q(sum(differences), 10**6 * 1600) < Q("0.0005")
    beta = run_path(str(CUTS.parent / "extremal/beta-potentials/verify.py"))
    records = json.loads((CUTS / "deletion-coupling/uniform/certificates.json").read_text())
    potential, = [row["potential"] for row in records if (row["k"], row["n"]) == (2, 8)]
    assert (potential["k"], potential["m"]) == (2, 6)
    _, short_upper = beta["bounds"](potential)
    assert short_upper < Q("0.8711")
    print("36 calibrated branch inequalities at 0.8716; unrestricted short upper < 0.8711.")


if __name__ == "__main__":
    main()
