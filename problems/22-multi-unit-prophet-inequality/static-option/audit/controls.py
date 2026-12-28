"""Check the reports, printed data and selected mutations, without editing any input."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from runpy import run_path
import re

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/"anc"
REC = ROOT/"verified"
verify = run_path(str(SRC/"verify.py"))
verify["source_files"]()


def require(test, why):
    if not test:
        raise ValueError(why)


def rejects(label, test, key):
    try:
        with redirect_stdout(StringIO()):
            test()
    except (ArithmeticError, ValueError) as error:
        require(key in str(error), (label, error))
        print("Rejected", label)
        return
    raise ValueError("did not reject " + label)


def printed():
    src = (ROOT/"option.tex").read_text(encoding="utf-8")
    block = src.split(r"\label{tab:rows}")[1].split(r"\bottomrule")[0]
    values = {}
    for word, j, b, a, A in re.findall(
            r"^([^&\n]+?) & \$\((\d),(\d)\)\$ & (\d+) & (\d+)\\\\$", block, re.M):
        name = word.strip().replace("Empty", "").strip("$").replace(r"\ts", "S").replace(r"\tr", "R")
        require((int(j), int(b)) == (2-name.count("S"), 3-name.count("R")), "wrong budgets")
        require(name not in values, "duplicate row")
        values[name] = int(a), int(A)
    four = run_path(str(SRC/"four.py"))
    require(values == four["ROWS"], "wrong decision probabilities")
    increments = src.split(r"\label{finitelaw}")[1].split(r"\bottomrule")[0]
    require(r"10^{-10}&0.971253108\cdot10^{10}" in increments, "rare layer")
    require(four["LEVELS"][0] == Q(1, 10**10) and
            four["HEIGHTS"][0] == Q("0.971253108")*10**10, "rare input")
    for q, v in zip(four["LEVELS"][1:], four["HEIGHTS"][1:]):
        a, b = divmod(q*10**9, 1)
        c, d = divmod(v*10**9, 1)
        require(b == d == 0 and f"0.{a:09d}&0.{c:09d}" in increments, "ordinary layer")
    print("The nine rows and three heights in the manuscript match the inputs.")


def modified(name, old, new):
    file = SRC/(name+".py")
    raw = file.read_text(encoding="utf-8")
    require(raw.count(old) == 1, name + " edit")
    trial = {"__file__": str(file), "__name__": "trial"}
    exec(compile(raw.replace(old, new), name, "exec"), trial)
    return trial


def main():
    printed()
    for name, digest in verify["REPORTS"].items():
        text = (REC/(Path(name).stem+".txt")).read_text(encoding="utf-8")
        require(verify["digest"](text) == digest, name)
    print("The three recorded calculations match.")
    for key in verify["PROOFS"]:
        report = (REC/(key+".txt")).read_text(encoding="utf-8").splitlines()
        require(report[0].startswith("Lean (version 4.19.0,"), "Lean version")
        rows = report[1:]
        def deps(a):
            verify["dependencies"](key, "\n".join(a))
        deps(rows)
        rejects(key+" omitted declaration", lambda: deps(rows[1:]), "number")
        rejects(key+" reversed order", lambda: deps(rows[::-1]), "theorem")
        rejects(key+" added assumption", lambda: deps([rows[0].replace("propext", "propext, Trial.fact")]
                                                     +rows[1:]), "axioms")
    wrong = modified("four", "108211598", "108211599")
    rejects("a changed table entry", wrong["main"], "table")
    wrong = modified("four", 'F(1, 5), F("0.90036")', 'F(17, 100), F("0.90036")')
    rejects("17 percent used for the lower bound", wrong["main"], "coverage")
    wrong = modified("four", 'F("0.900409")*P', 'F("0.90040")*P')
    rejects("an over-tight upper bound", wrong["main"], "static upper bound")
    wrong = modified("paths", 'mid == "SRRS"', 'mid == "SRSR"')
    rejects("the wrong separator", wrong["main"], "separator or interval count")
    wrong = modified("paths", 'signs["S", (1, 1)] == q0*', 'signs["S", (1, 1)] == -q0*')
    rejects("the wrong signed residual", wrong["main"], "missing shared residual")
    print("All eleven negative controls passed.")


if __name__ == "__main__":
    main()
