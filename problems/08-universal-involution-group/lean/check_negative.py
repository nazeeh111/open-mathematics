#!/usr/bin/env python3
"""Fail-closed checks for deliberately altered, in-memory certificate inputs."""
from contextlib import redirect_stdout
from io import StringIO
from make_pc_checks import Checks, HERE, M, eliminate, require


class Input:
    def __init__(self, source):
        self.source = source

    def read_text(self, encoding):
        return self.source


def reject(name, expected, trial):
    try:
        with redirect_stdout(StringIO()):
            trial()
    except ValueError as e:
        require(expected in str(e), f"{name} failed for the wrong reason: {e}")
        print(f"{name} rejected ({e})")
        return
    raise ValueError(f"{name} accepted")


def main():
    data = (HERE/"pc-table.txt").read_text(encoding="ascii")
    rows = (HERE/"pc-rows.txt").read_text(encoding="ascii")
    require("C 5 1 " not in data, "control needs the empty correction for 5,1")
    require(rows.startswith("O 1 1 2\nO 1 2 2\n"), "unexpected anchor choices")
    # The changed correction is triangular and satisfies the weight test,
    # but it violates the repeated-index overlap at (1,1,2).
    trial = Checks(Input(data + "C 5 1 11\n"))
    reject("inconsistent correction", "inconsistent overlap at (1, 1, 2)",
           lambda: trial.overlap(0, 0, 1))
    wrong = data.replace("B 5 2 2 1\n", "B 5 3 2 1\n", 1)
    reject("changed weight", "invalid parent pair", lambda: Checks(Input(wrong)))
    bad = rows.replace("O 1 2 2\n", "O 1 1 2\n", 1)
    correct = Checks(Input(data))
    reject("duplicate equation", "duplicate query", lambda: correct.equations(Input(bad)))
    # A full-size identity system with a repeated final row must fail.
    matrix = {i: 1 << i for i in range(M)}
    matrix[M-1] = 1 << (M-2)
    reject("dependent binary system", "rank deficiency", lambda: eliminate(matrix))


if __name__ == "__main__":
    main()
