"""Check the exact port relations of two one-cell changes to the capped mirror."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import capped_mirror


VARIANTS = {
    "reset": (19, tuple((value, value & 0b110) for value in range(7))),
    "filter": (21, tuple((value, value) for value in range(6))),
}


def modified_fixture(cell):
    width, original, readouts = capped_mirror.build()
    hinges = []
    for a in range(3 * width):
        row, column = divmod(a, width)
        if column + 1 < width:
            hinges.append((a, a + 1, column % 2))
        if row < 2:
            hinges.append((a, a + width, 2 + row % 2))
    labels = "".join(
        str(int(bit) ^ (cell in (a, b)))
        for (a, b, _), bit in zip(hinges, original, strict=True)
    )
    directed = []
    for (a, b, page), bit in zip(hinges, labels, strict=True):
        row, column = divmod(a, width)
        if int(bit) ^ ((row + column) % 2):
            a, b = b, a
        directed.append((a, b, page))
    return width, labels, readouts, directed


class OrderCNF:
    def __init__(self, width, directed):
        self.cells = range(3 * width)
        self.directed = directed
        self.variable = {pair: i for i, pair in enumerate(combinations(self.cells, 2), 1)}
        self.same_page = [
            (a, b, c, d)
            for (a, b, page), (c, d, other) in combinations(directed, 2)
            if page == other
        ]
        lt = self.less
        self.clauses = []
        for a, b, c in combinations(self.cells, 3):
            # With one oriented comparison per pair, these forbid both triangle cycles.
            self.clauses.extend(((-lt(a, b), -lt(b, c), lt(a, c)),
                                 (lt(a, b), lt(b, c), -lt(a, c))))
        self.clauses.extend((lt(a, b),) for a, b, _ in directed)
        for a, b, c, d in self.same_page:
            self.clauses.extend(((-lt(a, c), -lt(c, b), -lt(b, d)),
                                 (-lt(c, a), -lt(a, d), -lt(d, b))))

    def less(self, a, b):
        return self.variable[a, b] if a < b else -self.variable[b, a]

    def assumptions(self, readouts, pair):
        return tuple(
            self.less(a, b) if bit == "1" else self.less(b, a)
            for columns, value in zip(readouts, pair, strict=True)
            for (a, b), bit in zip(columns, f"{value:03b}", strict=True)
        )

    def write(self, path, extra):
        with path.open("w") as handle:
            handle.write(f"p cnf {len(self.variable)} {len(self.clauses) + len(extra)}\n")
            for clauses in (self.clauses, extra):
                handle.writelines(" ".join(map(str, clause)) + " 0\n" for clause in clauses)

    def check_model(self, output, readouts, expected):
        assigned = {
            int(token)
            for line in output.splitlines() if line.startswith("v ")
            for token in line[2:].split()
            if token != "0"
        }
        if {abs(value) for value in assigned} != set(self.variable.values()) or any(
            -value in assigned for value in assigned
        ):
            raise RuntimeError("solver did not provide a complete comparison assignment")
        order = sorted(
            self.cells,
            key=lambda a: sum(self.less(b, a) in assigned for b in self.cells if a != b),
        )
        rank = {cell: i for i, cell in enumerate(order)}
        if any((rank[a] < rank[b]) != (ident in assigned)
               for (a, b), ident in self.variable.items()):
            raise RuntimeError("solver comparisons do not form a strict total order")
        if any(rank[a] >= rank[b] for a, b, _ in self.directed):
            raise RuntimeError("witness violates a crease direction")
        if any(rank[a] < rank[c] < rank[b] < rank[d] or rank[c] < rank[a] < rank[d] < rank[b]
               for a, b, c, d in self.same_page):
            raise RuntimeError("witness has alternating same-page hinges")
        observed = tuple(int("".join(str(int(rank[a] < rank[b])) for a, b in ports), 2)
                         for ports in readouts)
        if observed != expected:
            raise RuntimeError(f"wrong witness readout: {observed}, expected {expected}")
        return order


def run_solver(solver, formula, expected_code, proof=None):
    command = [solver, "-q", str(formula)]
    if proof is not None:
        command = [solver, "-q", "--lrat", str(formula), str(proof)]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != expected_code:
        raise RuntimeError(f"{formula.name}: {result.stdout.strip()} {result.stderr.strip()}")
    return result.stdout


def check(name, solver, checker, directory):
    cell, expected = VARIANTS[name]
    width, labels, readouts, edges = modified_fixture(cell)
    encoding = OrderCNF(width, edges)
    directory.mkdir(parents=True, exist_ok=True)
    witness_formula = directory / "witness.cnf"
    witnesses = []
    for pair in expected:
        assumptions = encoding.assumptions(readouts, pair)
        encoding.write(witness_formula, [(lit,) for lit in assumptions])
        output = run_solver(solver, witness_formula, 10)
        witnesses.append(encoding.check_model(output, readouts, pair))
        print(f"{name}: {pair[0]:03b} -> {pair[1]:03b}", flush=True)
    witness_formula.unlink()
    formula = directory / "excluded.cnf"
    proof = directory / "excluded.lrat"
    blockers = [tuple(-lit for lit in encoding.assumptions(readouts, pair)) for pair in expected]
    encoding.write(formula, blockers)
    proof.unlink(missing_ok=True)
    run_solver(solver, formula, 20, proof if checker else None)
    if checker:
        subprocess.run([checker, str(formula), str(proof)], check=True)
    summary = {
        "width": width,
        "flipped_cell": cell,
        "labels": labels,
        "ports": readouts,
        "relation": expected,
        "witnesses": witnesses,
        "variables": len(encoding.variable),
        "exclusion_clauses": len(encoding.clauses) + len(blockers),
        "verification": "Lean LRAT replay" if checker else "CaDiCaL UNSAT",
    }
    (directory / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{name}: {len(expected)} exact pairs, {summary['exclusion_clauses']:,} exclusion "
          f"clauses ({summary['verification']})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=("all", *VARIANTS), default="all")
    parser.add_argument("--solver", help="path to a CaDiCaL executable")
    parser.add_argument("--lrat-checker", help="path to the compiled Lean LRAT checker")
    parser.add_argument("--certificate-dir", type=Path, help="keep exclusion CNFs, proofs and witnesses here")
    args = parser.parse_args()
    root = Path(capped_mirror.__file__).resolve().parent
    solver = args.solver or shutil.which("cadical")
    if solver is None:
        bundled = root.parent / "01-relation-algebra-61-65/lean/.lean-4.19.0/bin/cadical"
        if bundled.is_file():
            solver = str(bundled)
        else:
            parser.error("install CaDiCaL or pass --solver")
    variants = VARIANTS if args.variant == "all" else (args.variant,)
    if args.certificate_dir:
        for name in variants:
            check(name, solver, args.lrat_checker, args.certificate_dir / name)
    else:
        scratch = root / "lean/.build"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="asymmetric-capped-", dir=scratch) as temporary:
            for name in variants:
                check(name, solver, args.lrat_checker, Path(temporary) / name)


if __name__ == "__main__":
    main()
