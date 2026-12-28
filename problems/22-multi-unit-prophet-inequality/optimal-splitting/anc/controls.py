"""Exercise the published checks and reject plausible changes in memory."""
from pathlib import Path
from fractions import Fraction as Q
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO

HERE = Path(__file__).resolve().parent.parent
src = HERE / "anc"
direct = run_path(str(src / "brackets.py"))
primary = run_path(str(src / "check.py"))
dual = run_path(str(src / "dual.py"))


def insist(ok, reason):
    if not ok:
        raise ValueError(reason)


def rejects(label, operation, message):
    try:
        with redirect_stdout(StringIO()):
            operation()
    except ArithmeticError as exc:
        insist(message in str(exc), (label, exc))
        print("Rejected", label)
    else:
        raise ValueError("did not reject " + label)


def main():
    interval = primary["Box"]
    for x, lo, hi in [(-Q(1, 4), "-0.2500000000", "-0.2500000000"),
                      (Q(1, 4), "0.2500000000", "0.2500000000"),
                      (-Q(1, 3), "-0.3333333334", "-0.3333333333")]:
        insist(str(interval(x)) == f"[{lo}, {hi}]", "signed rounding")
    print("Signed decimal endpoints passed.")

    cells, cuts, weights = primary["CASES"][5]
    misplaced = cells[:]
    misplaced[0], misplaced[1] = misplaced[1], misplaced[0]
    rejects("reversed cells", lambda: primary["solve"](5, (misplaced, cuts, weights)),
            "contraction")
    prices = weights[:]
    prices[0] += 1000
    rejects("changed credit", lambda: primary["solve"](5, (cells, cuts, prices)),
            "contraction")

    trial = direct["FOUR"][:]
    j, b, threshold, t = trial[0]
    trial[0] = j, b, threshold + 10**8, t
    rejects("inferior four-draw policy",
            lambda: direct["lower_bound"](4, trial, Q(9068805166, 10**10)),
            "policy lower bound")

    dual["same_inputs"]()
    dual["X"][0] += 10**6
    rejects("moved contact", dual["same_inputs"], "different contact centers")
    dual["X"][0] -= 10**6
    dual["CELLS"].reverse()
    rejects("wrong label intervals", dual["same_inputs"], "different cells")
    dual["CELLS"].reverse()
    dual["same_inputs"]()

    raw = (src / "dual.py").read_text()
    altered = raw.replace("899726266", "899726264")
    insist(raw != altered, "upper endpoint not found")
    trial_module = {"__file__": str(src / "dual.py"), "__name__": "trial"}
    exec(compile(altered, "dual.py", "exec"), trial_module)
    rejects("insufficient upper endpoint", trial_module["main"], "printed bounds")
    print("All six negative controls passed.")


if __name__ == "__main__":
    main()
