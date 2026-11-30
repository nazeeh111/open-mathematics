"""Verify simultaneous resets in any subset of the odd-numbered frames."""

import argparse
import gzip
import json
from pathlib import Path
import shutil
import tempfile

import guard_transfer as g
from register_copy import layer_directions
from strip_join import hinges

NORMAL_BANK = g.guarded_bank


def reset_bank(frames, resets=(), *, phase=1):
    """Generate a mirrored grid, reversing the three crease labels at each reset.

    Frame numbers start at one. A reset turns the right copy of q8 into a
    constant zero, while all other readouts continue to be copied.
    """
    resets = frozenset(resets)
    if not resets <= set(range(1, frames + 1, 2)):
        raise ValueError("reset positions must be odd frame numbers in the bank")

    width, labels, marks = NORMAL_BANK(frames, phase=phase)
    cells = {width - 1 - marks[3 * (index - 1) + 2] for index in resets}
    edges = list(hinges(3, width))
    labels = "".join(
        str(1 - int(bit)) if a in cells or b in cells else bit
        for (a, b, _), bit in zip(edges, labels)
    )
    directions = set(layer_directions(width, labels))
    for cell in cells:
        assert sum(cell in (a, b) for a, b, _ in edges) == 3
        assert (cell + 2 * width, cell + width) in directions
        assert (cell + width, cell) in directions
    return width, labels, marks


def mutated_template(frames, start, reset, shift=0):
    """Generate one live section, with its mutated readout excluded from the flag."""
    _, _, marks = NORMAL_BANK(frames, phase=1)
    erased = marks[3 * (reset - 1) + 2] + shift

    def patched(size, *, double_cap=False, phase=1):
        assert size == frames and not double_cap
        return reset_bank(size, (reset,), phase=phase)

    live, _, reads = g.clauses_for(frames, start, shift=shift, phase=1, bank_builder=patched)
    return live, [pair for pair in reads if pair[0][0][0] != erased]


def history(clauses, boundary):
    return [
        clause for clause in clauses
        if all(v[0] >= boundary - g.WINDOW + 1 for pair in clause for v in pair)
    ]


def verify(certificate, solver, directory, lrat_checker):
    initial_live, _, _ = g.clauses_for(2, 0)
    base_history = history(initial_live, g.BOUNDARY)

    # In every pair the changed hinge endpoints are at offsets 7, 8, and 9
    # in its first frame. Its outgoing history begins at offset 11.
    for frames, number in ((2, 1), (4, 3)):
        width, _, marks = reset_bank(frames, (number,))
        cell = width - 1 - marks[3 * (number - 1) + 2]
        first_slice = g.CAP + g.FRAME * (number - 1)
        positions = {
            min(v % width, width - 1 - v % width) - first_slice
            for a, b, _ in hinges(3, width) if cell in (a, b) for v in (a, b)
        }
        assert positions == {7, 8, 9}
        assert max(positions) + g.WINDOW - 1 < 2 * g.FRAME

    live, reads = mutated_template(2, 0, 1)
    assert history(live, g.BOUNDARY) == base_history
    initial = g.CNF()
    initial.add_comparisons(live)
    initial.mismatch(reads, 0, g.BOUNDARY)
    initial.add(-initial.invariant(certificate, g.BOUNDARY))
    initial.prove("Reset choice in first pair", solver, directory, lrat_checker)

    start = g.BOUNDARY
    stop = start + 2 * g.FRAME
    live, reads = mutated_template(4, start, 3)
    assert (live, reads) == mutated_template(6, stop, 5, shift=-2 * g.FRAME)
    assert history(live, stop) == history(g.clauses_for(4, start)[0], stop)

    step = g.CNF()
    step.add_comparisons(base_history)
    step.add(step.invariant(certificate, start))
    step.add_comparisons(live)
    step.mismatch(reads, start, stop)
    step.add(-step.invariant(certificate, stop))
    step.prove("Reset choice in an interior pair", solver, directory, lrat_checker)

    # The same terminal phase works for every even bank size. The last reset
    # lies outside the diameter bound of every central-seam clause.
    _, terminal, _ = g.clauses_for(2, start, phase=1)
    assert terminal == g.clauses_for(4, stop, shift=-2 * g.FRAME, phase=1)[1]
    end = g.CNF()
    end.add_comparisons(base_history)
    end.add(end.invariant(certificate, start))
    end.add_comparisons(terminal)
    end.add(end.flag(start))
    end.prove("Termination after any subset of resets", solver, directory, lrat_checker)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", help="path to CaDiCaL")
    parser.add_argument("--lrat-checker", help="independent checker accepting CNF and LRAT paths")
    parser.add_argument("--skip-baseline", action="store_true",
                        help="only check reset obligations after replaying guard_transfer separately")
    args = parser.parse_args()
    solver = args.solver or shutil.which("cadical")
    if not solver:
        fallback = g.HERE.parent / "01-relation-algebra-61-65/lean/.lean-4.19.0/bin/cadical"
        if fallback.is_file():
            solver = str(fallback)
    if not solver:
        parser.error("install CaDiCaL or pass --solver")
    with gzip.open(g.CERTIFICATE, "rt") as source:
        certificate = json.load(source)
    scratch = g.HERE / "lean/.build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="arbitrary-reset-", dir=scratch) as temp:
        directory = Path(temp)
        if not args.skip_baseline:
            g.verify(certificate, solver, directory, lrat_checker=args.lrat_checker)
        verify(certificate, solver, directory, args.lrat_checker)


if __name__ == "__main__":
    main()
