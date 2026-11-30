"""Verify an inductive comparison certificate for two mirrored type-2 clause banks."""

import argparse
import gzip
from itertools import combinations
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from capped_mirror import LABELS as GUARDED_PAIR_LABELS
from clause_bank import build_bank
from register_copy import layer_directions
from strip_join import hinges

HERE = Path(__file__).resolve().parent
WINDOW = 16
FRAME = 13
CAP = 2
BOUNDARY = CAP + 2 * FRAME
CERTIFICATE = HERE / "guard_transfer.json.gz"


def guarded_bank(frames, *, double_cap=False, phase=0):
    """Return the label string and readouts for the guarded mirrored grid."""
    bank = build_bank([2] * frames)
    if double_cap and frames % 2:
        raise ValueError("a double-capped bank must contain an even number of frames")
    half = bank.width + CAP * (1 + double_cap)
    width = 2 * half
    arrows = {}

    def add(a, b):
        edge = min(a, b), max(a, b)
        assert edge not in arrows
        arrows[edge] = a < b

    def reflect(cell):
        row, column = divmod(cell, width)
        return row * width + width - 1 - column

    def reflect_half(cell):
        row, column = divmod(cell, width)
        return row * width + half - 1 - column

    def add_pair(a, b):
        add(a, b)
        add(reflect(a), reflect(b))

    for a, b in layer_directions(bank.width, bank.labels):
        row_a, col_a = divmod(a, bank.width)
        row_b, col_b = divmod(b, bank.width)
        add_pair(row_a * width + col_a + CAP, row_b * width + col_b + CAP)

    # The known width-30 fixture supplies exactly the far two columns and their join.
    for a, b in layer_directions(30, GUARDED_PAIR_LABELS):
        row_a, col_a = divmod(a, 30)
        row_b, col_b = divmod(b, 30)
        if max(col_a, col_b) <= CAP and min(col_a, col_b) < CAP:
            x, y = row_a * width + col_a, row_b * width + col_b
            add_pair(x, y)
            if double_cap:
                add_pair(reflect_half(y), reflect_half(x))

    if double_cap:
        # Reflecting and reversing arrows preserves the capped half.
        for (a, b), forward in arrows.items():
            if a % width < half and b % width < half:
                x, y = reflect_half(b), reflect_half(a)
                assert arrows[min(x, y), max(x, y)] == (forward == (x < y))

    # Phase zero has center seam signs (-,+,-), and phase one reverses them.
    for row in range(3):
        left = row * width + half - 1
        right = left + 1
        if (row % 2) ^ phase:
            add(left, right)
        else:
            add(right, left)

    labels = "".join(
        str(int(not arrows[a, b]) ^ (sum(divmod(a, width)) % 2))
        for a, b, _ in hinges(3, width)
    )
    assert len(arrows) == len(labels) == 5 * width - 3
    if frames == 1 and phase == 0:
        assert labels == GUARDED_PAIR_LABELS
    marks = [a % bank.width + CAP for clause in bank.readouts for a, _ in clause]
    return width, labels, marks


def clauses_for(frames, start, shift=0, *, double_cap=False, phase=0, bank_builder=guarded_bank):
    """Return live clauses, central-seam clauses, and readout pairs.

    A vertex is (paired slice, 2*row+arm). The latest slice of a live
    clause must meet start, so previously checked clauses need no replay.
    A clause is represented by the list of strict comparisons in it.
    """
    width, labels, marks = bank_builder(frames, double_cap=double_cap, phase=phase)
    half = width // 2

    def vertex(cell):
        row, column = divmod(cell, width)
        return min(column, width - 1 - column) + shift, 2 * row + (column >= half)

    def crosses(a, b, c, d):
        return (((c, a), (b, c), (d, b)), ((a, c), (d, a), (b, d)))

    start += shift
    edges = list(hinges(3, width))
    live = []
    terminal = []
    inner = [[] for _ in range(4)]
    center = [[] for _ in range(4)]
    for (a, b), (_, _, page) in zip(layer_directions(width, labels), edges):
        a, b = vertex(a), vertex(b)
        if (a[1] % 2) != (b[1] % 2):
            center[page].append((a, b))
            terminal.append(((a, b),))
        else:
            inner[page].append((a, b))
            if max(a[0], b[0]) >= start:
                live.append(((a, b),))

    recent = []
    for column in range(shift, half + shift):
        recent = [v for v in recent if column - v[0] < WINDOW]
        for lane in range(6):
            c = column, lane
            if column >= start:
                for a, b in combinations(recent, 2):
                    live.extend((((a, b), (b, c), (c, a)), ((b, a), (c, b), (a, c))))
            recent.append(c)

    for page in range(4):
        recent = []
        for a, b in sorted(inner[page], key=lambda edge: max(v[0] for v in edge)):
            latest = max(a[0], b[0])
            recent = [edge for edge in recent if latest - min(v[0] for v in edge) < WINDOW]
            if latest >= start:
                for c, d in recent:
                    if latest - min(a[0], b[0], c[0], d[0]) < WINDOW:
                        live.extend(crosses(a, b, c, d))
            recent.append((a, b))
        for i, (a, b) in enumerate(center[page]):
            for c, d in recent + center[page][:i]:
                slices = [v[0] for v in (a, b, c, d)]
                if max(slices) - min(slices) < WINDOW:
                    terminal.extend(crosses(a, b, c, d))

    marks = [column + shift for column in marks if column + shift >= start]
    readouts = [
        (((column, 0), (column, 4)), ((column, 1), (column, 5)))
        for column in marks
    ]
    return live, terminal, readouts


class CNF:
    def __init__(self):
        self.variables = {}
        self.clauses = []

    def variable(self, key):
        return self.variables.setdefault(key, len(self.variables) + 1)

    def lt(self, a, b):
        assert a != b
        return self.variable((a, b)) if a < b else -self.variable((b, a))

    def add(self, *lits):
        self.clauses.append(lits)

    def add_comparisons(self, clauses):
        for clause in clauses:
            self.add(*(self.lt(a, b) for a, b in clause))

    def flag(self, boundary):
        return self.variable(("mismatch", boundary))

    def mismatch(self, readouts, start, end):
        """The end flag is true iff a readout disagreed at or before this stage."""
        flags = [self.flag(start)] if start else []
        for left, right in readouts:
            a, b = self.lt(*left), self.lt(*right)
            x = self.variable(("different", left, right))
            self.add(-x, a, b)
            self.add(-x, -a, -b)
            self.add(x, a, -b)
            self.add(x, -a, b)
            flags.append(x)
        flag = self.flag(end)
        self.add(-flag, *flags)
        for x in flags:
            self.add(flag, -x)
        return flag

    def invariant(self, certificate, boundary):
        """Tseitin encoding of the supplied and/inverter circuit."""
        root, nodes = certificate
        value = [None, self.variable(("true",))]
        self.add(value[1])

        def lit(ref):
            return value[abs(ref)] if ref > 0 else -value[abs(ref)]

        for i, node in enumerate(nodes, 2):
            kind, *args = node
            if kind == "flag":
                result = self.flag(boundary)
            elif kind == "lt":
                (j, a), (k, b) = args
                assert -WINDOW < j <= -1 and -WINDOW < k <= -1
                assert 0 <= a < 6 and 0 <= b < 6
                result = self.lt((j + boundary, a), (k + boundary, b))
            elif kind == "and":
                a, b = args
                assert 1 <= abs(a) < i and 1 <= abs(b) < i
                a, b = lit(a), lit(b)
                result = self.variable(("circuit", boundary, i))
                self.add(-result, a)
                self.add(-result, b)
                self.add(result, -a, -b)
            else:
                raise ValueError(f"Unknown circuit node {kind!r}")
            value.append(result)
        assert 1 <= abs(root) < len(value)
        return lit(root)

    def prove(self, name, solver, directory, lrat_checker):
        path = directory / "obligation.cnf"
        with path.open("w") as handle:
            handle.write(f"p cnf {len(self.variables)} {len(self.clauses)}\n")
            handle.writelines(" ".join(map(str, clause)) + " 0\n" for clause in self.clauses)
        proof = directory / "obligation.lrat"
        if lrat_checker is None:
            command = [solver, "-q", str(path)]
        else:
            proof.unlink(missing_ok=True)
            command = [solver, "-q", "--lrat", str(path), str(proof)]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != 20 or "s UNSATISFIABLE" not in result.stdout:
            raise RuntimeError(f"{name}: {result.stdout.strip()} {result.stderr.strip()}")
        if lrat_checker is not None:
            subprocess.run([lrat_checker, str(path), str(proof)], check=True)
        print(f"{name}: UNSAT ({len(self.clauses):,} clauses)", flush=True)


def verify(certificate, solver, directory, *, double_cap=False, lrat_checker=None):
    live, terminal, readouts = clauses_for(1, 0)
    base = CNF()
    base.add_comparisons(live)
    base.add_comparisons(terminal)
    base.add(base.mismatch(readouts, 0, CAP + FRAME))
    base.prove("One-frame base", solver, directory, lrat_checker)

    initial_live, even_terminal, initial_reads = clauses_for(2, 0)
    initial = CNF()
    initial.add_comparisons(initial_live)
    initial.mismatch(initial_reads, 0, BOUNDARY)
    initial.add(-initial.invariant(certificate, BOUNDARY))
    initial.prove("Initialization after two frames", solver, directory, lrat_checker)

    first = clauses_for(3, BOUNDARY)
    second = clauses_for(4, BOUNDARY + FRAME)
    # Check the aligned period and page parity directly against generated grids.
    assert first == clauses_for(5, BOUNDARY + 2 * FRAME, shift=-2 * FRAME)
    assert second == clauses_for(6, BOUNDARY + 3 * FRAME, shift=-2 * FRAME)
    assert even_terminal == clauses_for(4, 0, shift=-2 * FRAME)[1]

    history = [
        clause for clause in initial_live
        if all(v[0] >= BOUNDARY - WINDOW + 1 for comp in clause for v in comp)
    ]

    def advance(cnf, spec, start):
        live, _, readouts = spec
        cnf.add_comparisons(live)
        cnf.mismatch(readouts, start, start + FRAME)

    step = CNF()
    step.add(step.invariant(certificate, BOUNDARY))
    step.add_comparisons(history)
    advance(step, first, BOUNDARY)
    advance(step, second, BOUNDARY + FRAME)
    step.add(-step.invariant(certificate, BOUNDARY + 2 * FRAME))
    step.prove("Induction across two frames", solver, directory, lrat_checker)

    even = CNF()
    even.add(even.invariant(certificate, BOUNDARY))
    even.add_comparisons(history)
    even.add_comparisons(even_terminal)
    even.add(even.flag(BOUNDARY))
    even.prove("Even termination", solver, directory, lrat_checker)

    odd = CNF()
    odd.add(odd.invariant(certificate, BOUNDARY))
    odd.add_comparisons(history)
    advance(odd, first, BOUNDARY)
    odd.add_comparisons(first[1])
    odd.add(odd.flag(BOUNDARY + FRAME))
    odd.prove("Odd termination", solver, directory, lrat_checker)

    if double_cap:
        for phase in (0, 1):
            specification = clauses_for(2, BOUNDARY, double_cap=True, phase=phase)
            assert specification == clauses_for(
                4, BOUNDARY + 2 * FRAME, shift=-2 * FRAME, double_cap=True, phase=phase
            )
            live, terminal, readouts = specification
            assert not readouts
            capped = CNF()
            capped.add(capped.invariant(certificate, BOUNDARY))
            capped.add_comparisons(history)
            capped.add_comparisons(live)
            capped.add_comparisons(terminal)
            capped.add(capped.flag(BOUNDARY))
            capped.prove(f"Double-cap termination (phase {phase})", solver, directory, lrat_checker)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", help="path to a CaDiCaL executable")
    parser.add_argument("--lrat-checker", help="independently replay every proof with this executable")
    parser.add_argument("--double-cap", action="store_true",
                        help="also verify both center seam phases for double-capped even banks")
    args = parser.parse_args()
    solver = args.solver or shutil.which("cadical")
    if solver is None:
        bundled = HERE.parent / "01-relation-algebra-61-65/lean/.lean-4.19.0/bin/cadical"
        if bundled.is_file():
            solver = str(bundled)
    if solver is None:
        parser.error("install CaDiCaL or pass --solver")
    with gzip.open(CERTIFICATE, "rt") as handle:
        certificate = json.load(handle)
    scratch = HERE / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="guard-transfer-", dir=scratch) as directory:
        verify(certificate, solver, Path(directory), double_cap=args.double_cap, lrat_checker=args.lrat_checker)


if __name__ == "__main__":
    main()
