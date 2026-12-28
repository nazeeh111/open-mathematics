"""Read the paper's numerical tables and check them against the exact reports."""
from ast import Assign, Name, literal_eval, parse
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
import re

BASE = Path(__file__).resolve().parents[1]


def need(test, why):
    if not test:
        raise ValueError(why)


def intervals(s):
    return [(Q(a), Q(b)) for a, b in re.findall(r"\[([\d.]+), *([\d.]+)\]", s)]


def table(s, label):
    text = s.split(r"\label{tab:" + label + "}", 1)[1].split(r"\end{table}", 1)[0]
    text = text.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    return [[p.strip().strip("$") for p in row[:-2].split("&")]
            for row in text.splitlines() if row.endswith(r"\\")]


def check(tex, report):
    lines = report.splitlines()
    rows = table(tex, "gain")
    need(len(rows) == 3, "Table 1 length")
    losses = intervals(tex.split(r"\label{losses}", 1)[1].split(r"\end{equation}", 1)[0])
    need(len(losses) == 3, "loss count")
    for method, (label, value, pct), loss in zip(("beta", "last", "sorted"), rows, losses):
        a = next(x for x in lines if x.startswith(method+" terminal loss "))
        b = next(x for x in lines if x.startswith(method+" fraction recovered "))
        need(intervals(a) == [loss, (Q(value), Q(value)+Q(1, 10**10))], "guarantee for " + label)
        need(pct.endswith(r"\%"), "missing percentage")
        center = Q(pct[:-2])/100
        need(all(abs(x-center) < Q(1, 20000) for x in intervals(b)[0]), "rounding")
    print("Table 1 and all three loss intervals match.")

    py = (BASE/"anc/check.py").read_text(encoding="utf-8")
    data = next(literal_eval(t.value) for t in parse(py).body
                if isinstance(t, Assign) and isinstance(t.targets[0], Name)
                and t.targets[0].id == "CASES")
    actual = table(tex, "data")
    expected = []
    for n, (cells, points, prices) in sorted(data.items()):
        expected.append([str(n), "0", "", "0", str(prices[0])])
        for i, ((j, b), x, price) in enumerate(zip(cells, points, prices[1:]), 1):
            expected.append(["", str(i), f"({j},{b})", str(x), str(price)])
    need(expected == actual and len(actual) == 12, "Table 2")
    print("Table 2 gives the twelve rows of input data in order.")

    first = lines.index("History, least unclipped mass, optimal cutoff, two support slopes")
    visits = {x.split()[0]: intervals(x) for x in lines[first+1:first+10]}
    rows = table(tex, "support")
    need(len(rows) == len(visits) == 9, "Table 3 length")
    for name, *entries in rows:
        key = name.replace("Empty", "root").replace(r"\sg", "S").replace(r"\rg", "R")
        numbers = visits.pop(key)
        need(len(numbers) == len(entries) == 4, key)
        for value, (lo, hi) in zip(entries, numbers):
            x = Q(value)
            if x in (0, 1):
                need(x == lo == hi, key)
            else:
                need(x <= lo <= hi < x+Q(1, 10**6), key)
    need(not visits, "unmatched row")
    print("Table 3 bounds all 36 entries at the nine distinct histories.")

    bounds = intervals(next(x for x in lines if x.startswith("Four breakpoints ")))
    shown = re.findall(r"\$(0\.45\d{3},0\.45\d{3},0\.66\d{3},0\.66\d{3})\$", tex)
    need(len(bounds) == 4 and len(shown) == 1, "Figure 4 caption")
    for printed, (lo, hi) in zip(shown[0].split(","), bounds):
        need(max(abs(x-Q(printed)) for x in (lo, hi)) < Q(1, 200000), "breakpoint")
    print("Figure 4 gives the rounded breakpoints in order.")


def main():
    verify = run_path(str(BASE/"anc/verify.py"))
    for name, digest in verify["REPORTS"].items():
        data = (BASE/"verified"/(Path(name).stem+".txt")).read_text(encoding="utf-8")
        need(verify["digest"](data) == digest, "recorded output for " + name)
    check((BASE/"shorten.tex").read_text(encoding="utf-8"),
          (BASE/"verified/check.txt").read_text(encoding="utf-8"))
    report = (BASE/"verified/lean.txt").read_text(encoding="utf-8").splitlines()
    need(report[0].startswith("Lean (version 4.19.0,"), "Lean version")
    verify["dependencies"]("\n".join(report[1:]))
    for trial in (report[1:-1], report[1:][::-1], report[1:]+[report[1]],
                  [x.replace("propext", "sorryAx") for x in report[1:]]):
        try:
            verify["dependencies"]("\n".join(trial))
        except ValueError:
            continue
        raise ValueError("altered Lean report was accepted")
    print("The eight reports match. Four altered Lean logs were rejected.")


if __name__ == "__main__":
    main()
