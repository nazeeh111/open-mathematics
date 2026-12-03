"""Enclose the mixed-horizon coefficient at k=2, n=3 by rational squaring."""

from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path


def main():
    if not __debug__:
        raise SystemExit("Run without -O for the short-optimizer checks.")
    problem = Path(__file__).resolve().parents[2]
    verifier = run_path(str(problem / "one-rejection" / "transfer" / "verify.py"))
    scale = verifier["SCALE"]
    r_lo, r_hi = verifier["ratio_bracket"](3)
    (p, q), (a, c), _ = verifier["body"](3, r_lo, r_hi)
    theta = (verifier["whole"](2) - p) * a
    assert a.high < theta.low and theta.high < scale
    # Here eta=q and A^2=4*c^2*q^3/(27*r).
    lo_sq = 4 * Q(c.low, scale) ** 2 * Q(q.low, scale) ** 3 / (27 * r_hi)
    hi_sq = 4 * Q(c.high, scale) ** 2 * Q(q.high, scale) ** 3 / (27 * r_lo)
    assert Q("0.04336909") ** 2 < lo_sq <= hi_sq < Q("0.04336910") ** 2
    print("0.04336909 < mixed-horizon coefficient < 0.04336910 at k=2, n=3.")


if __name__ == "__main__":
    main()
