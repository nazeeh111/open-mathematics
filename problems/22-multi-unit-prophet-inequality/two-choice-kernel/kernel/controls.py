"""Check the archived transcript and exercise the live rejection checks."""
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
validate = run_path(str(HERE/"replay.py"))["check_log"]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    report = (HERE/"transcript.txt").read_text(encoding="utf-8")
    start = report.index("Trusted external modules ")
    end = report.index("Source check repeated after replay")
    text = report[start:end]
    validate(text)
    need(report.endswith("Source check repeated after replay\n"), "source recheck")
    for line in ("Compiled the direct application",
                 "All 117 objects have the expected direct imports",
                 "Checked 2765 distinct declarations and 5 additional proofs",
                 "Skipped 130233 unsafe or partial implementation entries",
                 "Of these, 9 were marked as unsafe axioms"):
        need(report.splitlines().count(line) == 1, line)
    print("The archived report has the ten conclusions, dependency list and final checks.")
    events = [
        ("missing direct theorem", "Accepted Prophet58.IID.strict_original\n", "", "missing theorem"),
        ("repeated theorem", "Accepted Prophet58.IID.direct_drop",
         "Accepted Prophet58.IID.direct_eq", "missing theorem"),
        ("wrong application", "Checked 117/117 through PairGoal",
         "Checked 117/117 through Other", "missing application"),
        ("proof placeholder", "propext,", "sorryAx, propext,", "unexpected diagnostic"),
        ("additional axiom", "Quot.sound,", "Quot.sound, Extra.fact,", "axioms"),
        ("incomplete run", "Two-choice kernel replay passed\n", "", "missing conclusion"),
    ]
    for label, before, after, message in events:
        need(text.count(before) == 1, label)
        try:
            validate(text.replace(before, after))
        except ValueError as failure:
            need(str(failure) == message, label)
            print("Rejected", label)
        else:
            raise ValueError("accepted " + label)


if __name__ == "__main__":
    main()
