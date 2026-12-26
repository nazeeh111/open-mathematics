"""Reproduce the checked kernel inputs from the proof data."""

import sys
from pathlib import Path
from runpy import run_path


def expression(P):
    return " +\n      ".join(
        f"({v})" + (f"*t^{i}" if i else "") for i, v in enumerate(P.a) if v
    )


def gaussian(source):
    for module, pick in [
        ("SkewHermite", ("third", "upper", "lower")),
        ("SkewTrend", ("leading", "low1", "low3")),
    ]:
        body = [
            """import Prophet58.SkewDensity

/-! Exact decompositions into two squares and a polynomial with
nonnegative coefficients on the nonnegative half-line. -/
namespace Prophet58.Skew
noncomputable section
open Bulk.Normal
set_option maxHeartbeats 1200000
"""
        ]
        for name, n, u, v, r, c in run_path(str(source / "squares.py"))["decompose"](
            source
        ):
            tag, s = name.split("_")
            if tag not in pick:
                continue
            sign = "+" if s == "p" else "-"
            a = {
                "third": "h3 t" if sign == "+" else "-h3 t",
                "upper": f"h2 t {sign} h5 t/27",
                "lower": f"-h2 t {sign} h5 t/27",
                "leading": f"1/2+(6*t {sign} h3 t)/21",
                "low1": f"(2*t {sign} h3 t)^2",
                "low3": f"(6*t {sign} h3 t)^2",
            }[tag]
            body.append(f"""
theorem {name} {{t : ℝ}} (ht : 0 ≤ t) :
    ({a})*height t ≤ {c} := by
  apply compare {n} (by norm_num)
  have pos : 0 ≤ ({expression(u)})^2 +
    t*({expression(v)})^2 +
      {expression(r)} := by positivity
  convert pos using 1
  norm_num [series,Finset.sum_range_succ,Nat.factorial,h2,h3,h5]
  ring
""")
        body.append("\nend\nend Prophet58.Skew\n")
        yield module, "".join(body)


def generate(home):
    yield from run_path(str(home / "cube.py"))["cube"](home)
    yield from gaussian(home)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -I -B encode.py lean/Prophet58")
    for name, data in generate(Path(__file__).resolve().parent):
        path = Path(sys.argv[1]) / (name + ".lean")
        if path.read_bytes() != data.encode("utf-8"):
            raise ArithmeticError(name)
        print("Matched", name)
