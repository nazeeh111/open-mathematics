"""Fail-closed checks for the laws, integer table and Lean reports.

Run from the repository checkout. All alterations are confined to memory.
"""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

BASE = Path(__file__).resolve().parents[1]
seen = []


def reject(label, call, exception=ValueError):
    try:
        with redirect_stdout(StringIO()):
            call()
    except exception:
        seen.append(label)
        return
    raise ValueError("accepted " + label)


def main():
    v = run_path(str(BASE/"anc/verify.py"))
    c = run_path(str(BASE/"anc/curvature.py"))
    v["source_files"]()
    for key in v["PROOFS"]:
        output = (BASE/"verified"/(key+".txt")).read_text(encoding="utf-8")
        v["dependencies"](key, output)
        reject(key+" missing theorem", lambda: v["dependencies"](key, output.split("\n", 1)[1]))
        reject(key+" new axiom", lambda: v["dependencies"](
            key, output.replace("propext", "propext, sorryAx", 1)))
        reject(key+" wrong name", lambda: v["dependencies"](
            key, output.replace("'", "'Other.", 1)))
    _, table = c["base_files"]()
    reject("altered rate", lambda: c["Trial"](table.raw.replace(b"0", b"1", 1)), ArithmeticError)
    reject("missing final byte", lambda: c["Trial"](table.raw[:-1]), ArithmeticError)
    reject("short table", lambda: c["unpack"](b"65536\n"), ArithmeticError)
    reject("nonpositive denominator", lambda: c["ceil"](3, 0), ArithmeticError)
    tickets = run_path(str(BASE/"anc/tickets.py"))
    check = tickets["check"]
    namespace = check.__globals__
    for name in ("value", "expect_formula", "second", "enumerate_counts"):
        old = namespace[name]
        try:
            def bad(m, *args):
                return old(m, *args) + int(m == 21)
            namespace[name] = bad
            reject(name+" at horizon 21", check, ArithmeticError)
        finally:
            namespace[name] = old
    if len(seen) != 14:
        raise ValueError("test count")
    for name in seen:
        print("Rejected", name)


if __name__ == "__main__":
    main()
