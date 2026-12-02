"""Shorten a straight three-row run in an otherwise unrestricted MV map."""

import argparse
from dataclasses import dataclass
from itertools import permutations, product

from strip_join import hinges
from succinct import input_valid, lower_is_first


@dataclass(frozen=True)
class Reduction:
    width: int
    labels: str
    first: int
    length: int
    original_width: int
    outer_forward: bool
    top_first: bool

    def lift(self, order):
        """Lift a reduced stack by expanding a single column in the run."""
        extra = self.original_width - self.width
        if not extra:
            return tuple(order)
        lifted = []
        for cell in order:
            row, col = divmod(cell, self.width)
            if col == self.first:
                copies = range(col, col + extra + 1)
                if self.outer_forward == (row == 1):
                    copies = reversed(copies)
                lifted.extend(row * self.original_width + j for j in copies)
            else:
                lifted.append(
                    row * self.original_width + col + (extra if col > self.first else 0)
                )
        return tuple(lifted)

    def use_forced_order(self):
        """Bound the number of placements of the outside cells by 32^width."""
        outside = 3 * (self.original_width - self.length)
        return (
            self.length >= 2
            and outside * (3 * self.width - 1).bit_length() <= 5 * self.width
        )

    def orders_extending_run(self):
        """Enumerate just the permutations respecting the forced rank chain."""
        n = self.width
        length = self.length - (self.original_width - n)
        run = range(self.first, self.first + length)
        rows = (0, 1, 2) if self.top_first else (2, 1, 0)
        chain = []
        outside = [v for v in range(3 * n) if v % n not in run]
        for row in rows:
            cols = run if self.outer_forward != (row == 1) else reversed(run)
            chain.extend(row * n + c for c in cols)
        for positions in permutations(range(3 * n), len(outside)):
            free = dict(zip(positions, outside, strict=True))
            inside = iter(chain)
            yield tuple(free[i] if i in free else next(inside) for i in range(3 * n))


def reduce_run(n, bits):
    if not input_valid(n, bits):
        raise ValueError("expected 5n-3 binary labels and n >= 1")

    def direction(row, col, transverse):
        return lower_is_first(n, bits, row, col, transverse)

    first = length = 0
    top_first = outer_forward = False
    previous = None
    for c in range(n - 1):
        vertical = direction(0, c, True)
        along = direction(0, c, False)
        pattern = (vertical, along)
        good = vertical == direction(1, c, True) == direction(
            0, c + 1, True
        ) == direction(1, c + 1, True) and along == direction(2, c, False) != direction(
            1, c, False
        )
        if good:
            if pattern != previous:
                start = c
            if c - start + 2 > length:
                first, length = start, c - start + 2
                top_first, outer_forward = pattern
            previous = pattern
        else:
            previous = None
    limit = 3 * (n - length) + 3
    if length <= limit:
        return Reduction(n, bits, first, length, n, outer_forward, top_first)
    retained = limit - ((limit - length) % 2)
    extra = length - retained
    width = n - extra
    labels = []
    for a, _, page in hinges(3, width):
        row, col = divmod(a, width)
        source = col if col <= first else col + extra
        forward = direction(row, source, page >= 2)
        labels.append(str(int(not forward) ^ ((row + col) % 2)))
    return Reduction(width, "".join(labels), first, length, n, outer_forward, top_first)


def straight_labels(n, top_first, outer_forward):
    result = []
    for a, _, page in hinges(3, n):
        row, col = divmod(a, n)
        forward = outer_forward != (row == 1) if page < 2 else top_first
        result.append(str(int(not forward) ^ ((row + col) % 2)))
    return "".join(result)


def check(solver=None):
    from longitudinal_code import directed_hinges, order_labels, solve, valid_order

    for width in (4, 5, 30, 31):
        for top, forward in product((False, True), repeat=2):
            bits = straight_labels(width, top, forward)
            reduced = reduce_run(width, bits)
            assert reduced.width == 2 + width % 2
            assert valid_order(solve(width, bits), directed_hinges(width, bits))
            small = solve(reduced.width, reduced.labels)
            full = reduced.lift(small)
            assert sorted(full) == list(range(3 * width))
            assert valid_order(full, directed_hinges(width, bits))
    print(
        "Verified four orientations, both width parities, and lifted full-run witnesses."
    )

    # Attach an outside column to either end and test the normal solver entry point.
    for n in (14, 15):
        order = (
            2 * n,
            n,
            0,
            *range(1, n),
            *(n + i for i in reversed(range(1, n))),
            *(2 * n + i for i in range(1, n)),
        )
        for flip in (False, True):
            placed = tuple(
                (v // n) * n + (n - 1 - v % n if flip else v % n) for v in order
            )
            bits = order_labels(n, placed)
            reduction = reduce_run(n, bits)
            assert reduction.length == n - 1 and reduction.width <= 7
            found = solve(n, bits)
            assert sorted(found) == list(range(3 * n)) and valid_order(
                found, directed_hinges(n, bits)
            )
    print("End-to-end recognition and lifting passed with either end outside the run.")
    if solver:
        check_completions(solver)


def check_completions(solver):
    import random
    import subprocess
    import tempfile
    from pathlib import Path

    from asymmetric_capped import OrderCNF
    from closure import problem
    from longitudinal_code import directed_hinges, valid_order

    rng = random.Random(20261202)
    results = {10: 0, 20: 0}
    scratch = Path(__file__).with_name("lean") / ".build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as d:
        cnf = Path(d) / "grid.cnf"
        for left, right, top, forward in product(
            (0, 2), (1, 2), (False, True), (False, True)
        ):
            t = 3 * (left + right) + 8
            n = left + t + right
            edges = list(hinges(3, n))
            bits = {
                (a, b): int(label)
                for (a, b, _), label in zip(
                    edges, straight_labels(n, top, forward), strict=True
                )
            }
            # Choose unconstrained seam bits outside the run; complete the
            # longitudinal labels there by vertex parity from the middle row.
            for c in range(n):
                if not left <= c < left + t:
                    for r in (0, 1):
                        a = r * n + c
                        bits[a, a + n] = rng.randrange(2)
            for c in range(n - 1):
                if left <= c and c + 1 < left + t:
                    continue
                middle = rng.randrange(2)
                bits[n + c, n + c + 1] = middle
                for r, outer in ((0, 0), (1, 2)):
                    a = r * n + c
                    bits[outer * n + c, outer * n + c + 1] = (
                        1 ^ middle ^ bits[a, a + n] ^ bits[a + 1, a + 1 + n]
                    )
            original = "".join(str(bits[a, b]) for a, b, _ in edges)
            reduced = reduce_run(n, original)
            assert reduced.width < n
            answers = []
            for size, assignment in ((n, original), (reduced.width, reduced.labels)):
                enc = OrderCNF(size, problem(size, assignment)[0])
                enc.write(cnf, ())
                run = subprocess.run(
                    [solver, "-q", str(cnf)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                assert run.returncode in (10, 20)
                answers.append(run.returncode)
                if run.returncode == 10:
                    order = enc.check_model(run.stdout, (), ())
                    if size != n:
                        lifted = reduced.lift(order)
                        assert sorted(lifted) == list(range(3 * n))
                        assert valid_order(lifted, directed_hinges(n, original))
            assert answers[0] == answers[1]
            results[answers[0]] += 1
    print(
        f"SAT comparison of original and reduced grids: {results[10]} foldable and {results[20]} unfoldable."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("width", nargs="?", type=int)
    parser.add_argument("bits", nargs="?")
    parser.add_argument(
        "--solver", help="also cross-check nontrivial reductions with CaDiCaL"
    )
    args = parser.parse_args()
    if args.check:
        check(args.solver)
    elif args.width and args.bits:
        kernel = reduce_run(args.width, args.bits)
        print(kernel.width, kernel.labels)
    else:
        parser.error("supply width and labels, or --check")
