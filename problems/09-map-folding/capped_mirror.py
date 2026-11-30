"""Verify a mirrored type-2 clause pair with two-column exterior guards."""

import argparse
from itertools import combinations, product
from time import perf_counter

from clause_bank import Bank, FRAMES, verify
from closure import maekawa, problem
from strip_join import hinges


CAP = ((True, True, False), (False, True, True))
LABELS = (
    "010100101010010100110011110010110100100110111000010111111001100100000101101"
    "001000011110100101101001111100001111011101011011100100110110011011000100"
)
# Each order is a witness for the left capped half in width-15 row-major IDs.
WITNESSES = {
    "000": "2 15 0 1 16 31 32 17 18 33 30 3 8 40 41 9 10 11 14 44 29 26 27 28 43 13 12 42 25 24 21 20 35 36 39 38 37 5 6 7 4 34 19 22 23",
    "001": "2 15 0 1 16 31 32 17 18 33 30 3 8 9 10 11 14 40 41 44 29 26 25 24 27 28 21 20 35 36 43 42 39 38 37 5 6 13 12 7 4 34 19 22 23",
    "010": "2 15 0 1 16 31 32 17 18 33 30 3 8 40 41 9 10 11 14 44 29 26 27 28 43 13 12 42 25 24 21 20 35 36 39 5 6 7 4 38 37 34 19 22 23",
    "011": "2 15 0 1 16 31 32 17 18 33 30 3 8 9 10 11 14 40 41 44 29 26 25 24 27 28 21 20 35 36 43 42 39 5 6 13 12 7 4 38 37 34 19 22 23",
    "100": "2 15 0 1 16 31 32 17 18 33 30 3 8 40 41 9 10 11 14 44 29 26 25 24 21 20 35 5 6 36 27 28 43 13 12 42 39 38 37 7 4 34 19 22 23",
    "101": "2 15 0 1 16 31 32 17 18 33 30 3 8 9 10 11 14 40 41 44 29 26 25 24 21 20 35 5 6 36 27 28 43 42 39 13 12 38 37 7 4 34 19 22 23",
    "110": "2 15 0 1 16 31 32 17 18 33 30 40 41 3 8 9 10 11 14 44 29 26 25 24 21 20 27 28 43 13 12 5 6 7 4 42 35 36 39 38 37 34 19 22 23",
}


def build():
    """Construct the capped pair from the unchanged frame and cap arrows."""
    frame = FRAMES[2]
    half = frame.width + len(CAP)
    width = 2 * half
    arrows = {}

    def lift(cell):
        row, column = divmod(cell, frame.width)
        return row * width + column + len(CAP)

    def mirror(cell):
        row, column = divmod(cell, width)
        return row * width + width - 1 - column

    def direct(a, b, forward=True):
        edge = min(a, b), max(a, b)
        assert edge not in arrows
        arrows[edge] = (a < b) == forward

    for a, b, _ in problem(frame.width, frame.labels)[0]:
        direct(lift(a), lift(b))
        direct(mirror(lift(a)), mirror(lift(b)))

    for column in reversed(range(len(CAP))):
        directions = CAP[column]
        for row, forward in enumerate(directions):
            a = row * width + column
            direct(a, a + 1, forward)
            direct(mirror(a), mirror(a + 1), forward)
            if row < 2:
                existing = arrows[a + 1, a + 1 + width]
                rung = 1 ^ forward ^ directions[row + 1] ^ existing
                direct(a, a + width, rung)
                direct(mirror(a), mirror(a + width), rung)

    for row in range(3):
        a = row * width + half - 1
        direct(a, a + 1, row == 1)

    edges = list(hinges(3, width))
    assert arrows.keys() == {(a, b) for a, b, _ in edges}
    labels = "".join(str(int(not arrows[a, b]) ^ (sum(divmod(a, width)) % 2))
                     for a, b, _ in edges)
    assert labels == LABELS and maekawa(width, labels)
    left = tuple((lift(column), lift(2 * frame.width + column)) for column in frame.columns)
    right = tuple((mirror(a), mirror(b)) for a, b in left)
    return width, labels, (left, right)


def verify_diagonal(width, labels, readouts):
    half = width // 2
    expected = {"".join(bits) for bits in product("01", repeat=3)} - {"111"}
    assert WITNESSES.keys() == expected
    for state, order in WITNESSES.items():
        full = []
        for cell in map(int, order.split()):
            row, column = divmod(cell, half)
            a = row * width + column
            b = row * width + width - 1 - column
            full.extend((a, b) if (row + column) % 2 else (b, a))
        assert verify(Bank(width, labels, readouts, tuple(full)), (state, state))


def encode_order(width, labels):
    """Encode the exact total-order model as Boolean clauses in SMT-LIB."""
    def lt(a, b):
        return f"p{a}_{b}" if a < b else f"(not p{b}_{a})"

    cells = range(3 * width)
    lines = [f"(declare-fun p{a}_{b} () Bool)" for a, b in combinations(cells, 2)]
    for a, b, c in combinations(cells, 3):
        # A total tournament is transitive exactly when it has no directed triangle.
        lines.extend((
            f"(assert (or {lt(b, a)} {lt(c, b)} {lt(a, c)}))",
            f"(assert (or {lt(a, b)} {lt(b, c)} {lt(c, a)}))",
        ))
    directed, same_page = problem(width, labels)
    lines.extend(f"(assert {lt(a, b)})" for a, b, _ in directed)
    for a, b, c, d in same_page:
        # Each alternating endpoint order is a chain of three inequalities.
        lines.extend((
            f"(assert (or {lt(c, a)} {lt(b, c)} {lt(d, b)}))",
            f"(assert (or {lt(a, c)} {lt(d, a)} {lt(b, d)}))",
        ))
    return "\n".join(lines)


def verify_no_mismatch(width, labels, readouts):
    import z3

    solver = z3.SolverFor("QF_FD")
    solver.from_string(encode_order(width, labels))

    def lt(a, b):
        return z3.Bool(f"p{a}_{b}") if a < b else z3.Not(z3.Bool(f"p{b}_{a}"))

    for index, ((a, b), (c, d)) in enumerate(zip(*readouts)):
        for assumptions in ((lt(a, b), lt(d, c)), (lt(b, a), lt(c, d))):
            assert solver.check(*assumptions) == z3.unsat, (index, assumptions)
    assert solver.check(*(lt(a, b) for a, b in readouts[0])) == z3.unsat


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--labels", action="store_true", help="print the full MV label string")
    mode.add_argument("--witness-only", action="store_true", help="check the seven witnesses without Z3")
    args = parser.parse_args()
    width, labels, readouts = build()
    if args.labels:
        print(labels)
        return
    start = perf_counter()
    verify_diagonal(width, labels, readouts)
    print(f"3 x {width}: all seven legal diagonal states witnessed", flush=True)
    if not args.witness_only:
        try:
            verify_no_mismatch(width, labels, readouts)
        except ModuleNotFoundError as error:
            if error.name != "z3":
                raise
            parser.error("the SAT replay requires z3-solver (python3 -m pip install z3-solver)")
        print(f"All six directed mismatches and state 111 are UNSAT ({perf_counter() - start:.2f} s)")


if __name__ == "__main__":
    main()
