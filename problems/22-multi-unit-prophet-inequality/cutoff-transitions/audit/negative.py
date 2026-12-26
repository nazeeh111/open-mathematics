"""Challenge the sign and coverage tests with damaged copies of real outputs.

The test never changes the reference files. Recompute the numerical
bounds with anc/replay.sh before comparing them to the verified copies.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verified"
C = run_path(str(ROOT / "anc" / "combine.py"))
TABLES = ("prices", "ordinary", "pair", "alternate", "two", "upper", "lower")


def run():
    results = StringIO()
    with redirect_stdout(results):
        C["pair_check"](OUT)
        C["many"](OUT)
    if results.getvalue() != (OUT / "combine.txt").read_text():
        raise ValueError("reference summary mismatch")
    print("Reference summary reproduced")
    data = {key: (OUT / (key + ".txt")).read_text() for key in TABLES}
    with TemporaryDirectory() as work:
        root = Path(work)
        for key, text in data.items():
            (root / (key + ".txt")).write_text(text)

        def reject(table, i, changes, reason, label):
            target = root / (table + ".txt")
            lines = data[table].splitlines()
            if changes is None:
                del lines[i]
            else:
                fields = lines[i].split()
                for j, value in changes.items():
                    fields[j] = str(value)
                lines[i] = " ".join(fields)
            target.write_text("\n".join(lines) + "\n")
            check = "many" if table in ("upper", "lower") else "pair_check"
            try:
                with redirect_stdout(StringIO()):
                    C[check](root)
            except ArithmeticError as error:
                if str(error) != reason:
                    raise
            else:
                raise ArithmeticError(f"accepted {label}")
            print("Rejected", label)
            target.write_text(data[table])

        reject("prices", -1, None, "index set", "missing tail anchor")
        reject("ordinary", 0, {5: 0}, "support", "absent four-draw law")
        reject("ordinary", 35, {2: 844281866507}, "strict adjacent infima",
               "zero adjacent difference at 38 draws")
        reject("ordinary", 1, {3: 1}, "separator", "infeasible upper cutoff")
        reject("pair", 0, {3: 186238959663, 5: 1}, "target margin",
               "positive difference below the target")
        reject("pair", -1, {3: 311436266982, 5: 0}, "nonpositive slack",
               "equality at the claimed strict endpoint")
        reject("alternate", 0, {2: 676361905936}, "alternate input",
               "replacing the ordinary cutoff by the dual cutoff")
        reject("two", 0, {3: 304761651558, 5: -5000000000}, "margin failure",
               "insufficient lower bound at 34 draws")
        reject("two", 5, {3: 311805035124, 5: 0}, "loss",
               "equality at the first loss failure")
        reject("two", 55, {1: 827000000000}, "anchor", "wrong intermediate anchor")
        reject("two", -1, None, "index set", "hole before the infinite range")
        reject("upper", 0, {4: 427476}, "threshold on proposed loss",
               "reduced capacity-interval cutoff")
        reject("upper", 0, {5: 333893882560}, "allowance", "one tick above allowance")
        reject("upper", 4, {1: 8}, "coverage", "gap in the capacity intervals")
        reject("upper", -1, {2: 0}, "debit", "omitted hinge fee")
        reject("lower", 0, {6: 39}, "line", "unsupported selection count")
        reject("lower", 0, {9: 0}, "lower bound", "incorrect exceptional slack")
        reject("lower", -1, None, "pivots", "missing final pivotal witness")
        if any((OUT / (key + ".txt")).read_text() != text for key, text in data.items()):
            raise ValueError("reference file changed")
        print("All 18 negative tests passed")


if __name__ == "__main__":
    run()
