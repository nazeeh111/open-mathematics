"""Replay a physical decision counterexample to the signed comparison LP."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from asymmetric_capped import OrderCNF, run_solver
from closure import maekawa, problem
from equality_stream import encode_word
from signed_lp import verify_witness
from signed_order_bound import verify_order_cut

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "signed_gap.json"


def load_fixture():
    """Read the lexicographic row-major upper triangle as exact fractions."""
    data = json.loads(FIXTURE.read_text())
    width, labels = encode_word(data["word"])
    if width != 16 or labels != data["labels"] or not maekawa(width, labels):
        raise ValueError("fixture word does not encode the required locally valid map")
    denominator = data["denominator"]
    numerators = "".join(data["upper_triangle"])
    if denominator != 2 or set(numerators) - set("012"):
        raise ValueError("expected exact half-integral comparisons")
    comparisons = tuple(Fraction(int(n), denominator) for n in numerators)
    verify_witness(labels, comparisons)
    verify_order_cut(width, *problem(width, labels), data["upper_strip_pair_weights"],
                     row_count=2, expected_minimum=4, expected_states=12189)
    return width, labels


def check(solver, checker):
    width, labels = load_fixture()
    print(f"Verified the rational witness for the locally valid 3 x {width} grid.", flush=True)
    if solver is None:
        return
    directed, _ = problem(width, labels)
    cnf = OrderCNF(width, directed)
    scratch = HERE / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="signed-gap-", dir=scratch) as directory:
        formula = Path(directory) / "order.cnf"
        proof = Path(directory) / "order.lrat"
        cnf.write(formula, [])
        run_solver(solver, formula, 20, proof)
        subprocess.run([checker, str(formula), str(proof)], check=True)
    print(f"Verified there is no folding order ({len(cnf.clauses):,} clauses).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="also replay the folding exclusion")
    parser.add_argument("--solver", help="path to CaDiCaL")
    parser.add_argument("--lrat-checker", help="path to the independent Lean LRAT checker")
    args = parser.parse_args()
    if args.check:
        solver = args.solver or shutil.which("cadical")
        if not solver or not args.lrat_checker:
            parser.error("--check requires CaDiCaL and --lrat-checker")
        check(solver, args.lrat_checker)
    else:
        check(None, None)


if __name__ == "__main__":
    main()
