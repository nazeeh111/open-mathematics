"""Check exact port relations for three adjacent-frame fixtures."""

import argparse
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

import clause_bank
from asymmetric_capped import OrderCNF, run_solver
from strip_join import hinges


SEAMS = {
    "-+-": (False, True, False),
    "+-+": (True, False, True),
}


def fixture(seam, *, reflect_right=False, flips=()):
    frame = clause_bank.FRAMES[2]
    width = 2 * frame.width
    directions = {}

    def lift(cell, side):
        row, col = divmod(cell, frame.width)
        if side and reflect_right:
            col = frame.width - 1 - col
        return row * width + side * frame.width + col

    for (a, b, _), label in zip(hinges(3, frame.width), frame.labels, strict=True):
        row, col = divmod(a, frame.width)
        toggled = int(label) ^ (a in flips) ^ (b in flips)
        forward = (toggled ^ ((row + col) % 2)) == 0
        for side in (0, 1):
            u, v = lift(a, side), lift(b, side)
            directions[min(u, v), max(u, v)] = forward if u < v else not forward
    for row, forward in enumerate(SEAMS[seam]):
        a = row * width + frame.width - 1
        directions[a, a + 1] = forward

    labels, edges = [], []
    for a, b, page in hinges(3, width):
        row, col = divmod(a, width)
        forward = directions.pop((a, b))
        labels.append(str(int(not forward) ^ ((row + col) % 2)))
        edges.append((a, b, page) if forward else (b, a, page))
    if directions:
        raise RuntimeError("constructed a comparison outside the full crease set")
    readouts = tuple(
        tuple((lift(j, side), lift(2 * frame.width + j, side)) for j in frame.columns)
        for side in (0, 1)
    )
    return width, "".join(labels), readouts, edges


def split_tail(word):
    return ((word >> 1) & 1) != (word & 1)


def allowed_pairs(seam):
    return [
        (left, right)
        for left, right in product(range(7), repeat=2)
        if split_tail(left) or (split_tail(right) if seam == "-+-" else bool(right & 3))
    ]


def check(name, seam, solver, checker, directory):
    reflect_right = name == "wire"
    flips = (8, 18) if reflect_right else ()
    width, labels, readouts, edges = fixture(seam, reflect_right=reflect_right, flips=flips)
    encoding = OrderCNF(width, edges)
    relation = [(0, 0), (4, 4)] if reflect_right else allowed_pairs(seam)
    directory.mkdir(parents=True, exist_ok=True)
    witness_formula = directory / "witness.cnf"
    witnesses = []

    start = monotonic()
    for pair in relation:
        assumptions = encoding.assumptions(readouts, pair)
        encoding.write(witness_formula, [(literal,) for literal in assumptions])
        model = run_solver(solver, witness_formula, 10)
        witnesses.append(encoding.check_model(model, readouts, pair))
    witness_formula.unlink()
    witness_seconds = monotonic() - start

    formula = directory / "excluded.cnf"
    proof = directory / "excluded.lrat"
    blockers = [tuple(-literal for literal in encoding.assumptions(readouts, pair))
                for pair in relation]
    encoding.write(formula, blockers)
    proof.unlink(missing_ok=True)
    start = monotonic()
    run_solver(solver, formula, 20, proof)
    solve_seconds = monotonic() - start
    start = monotonic()
    subprocess.run([checker, str(formula), str(proof)], check=True)
    replay_seconds = monotonic() - start

    result = {
        "width": width,
        "fixture": name,
        "seam": seam,
        "reflect_right": reflect_right,
        "flipped_local_cells": flips,
        "labels": labels,
        "ports": readouts,
        "relation": relation,
        "witnesses": witnesses,
        "variables": len(encoding.variable),
        "exclusion_clauses": len(encoding.clauses) + len(blockers),
        "witness_seconds": witness_seconds,
        "solve_seconds": solve_seconds,
        "replay_seconds": replay_seconds,
    }
    (directory / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{name} ({seam}): {len(relation)} checked rank witnesses and LRAT exclusion "
          f"({result['exclusion_clauses']:,} clauses)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=("all", "seams", "wire"), default="all")
    parser.add_argument("--solver", help="path to a CaDiCaL executable")
    parser.add_argument("--lrat-checker", required=True, help="path to the compiled Lean LRAT checker")
    parser.add_argument("--certificate-dir", type=Path, help="preserve exclusion proofs and witness data")
    args = parser.parse_args()
    root = Path(clause_bank.__file__).resolve().parent
    solver = args.solver or shutil.which("cadical")
    if solver is None:
        bundled = root.parent / "01-relation-algebra-61-65/lean/.lean-4.19.0/bin/cadical"
        if not bundled.is_file():
            parser.error("install CaDiCaL or pass --solver")
        solver = str(bundled)

    def run(directory):
        cases = []
        if args.variant != "wire":
            cases.extend((("minus-plus-minus", "-+-"), ("plus-minus-plus", "+-+")))
        if args.variant != "seams":
            cases.append(("wire", "-+-"))
        for name, seam in cases:
            check(name, seam, solver, args.lrat_checker, directory / name)

    if args.certificate_dir:
        run(args.certificate_dir)
    else:
        scratch = root / "lean/.build"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="paired-clause-", dir=scratch) as directory:
            run(Path(directory))


if __name__ == "__main__":
    main()
