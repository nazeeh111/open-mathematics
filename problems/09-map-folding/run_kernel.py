"""Shorten a straight three-row run in an otherwise unrestricted MV map."""

import argparse
from dataclasses import dataclass
from itertools import permutations, product

from monotone_packets import homogeneous_order, lift_packets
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
    directions: tuple[bool, ...] = ()
    mode: str = "ordered"

    def whole_order(self):
        if self.length < 2 or self.length != self.original_width:
            return None
        rungs = tuple(
            lower_is_first(self.width, self.labels, r, 0, True) for r in (0, 1)
        )
        return homogeneous_order(self.original_width, self.directions, rungs)

    def lift(self, order):
        """Reinsert the removed columns into a valid reduced stack."""
        extra = self.original_width - self.width
        if not extra:
            return tuple(order)
        if self.mode == "packets":
            return lift_packets(self, order)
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
            self.mode == "ordered"
            and self.length >= 2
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

    # Keep the strongest available bound when several runs qualify.
    best = (n, True, 0)
    chosen = (0, 0, (), False, "none")
    start = 0
    previous = None
    for c in range(n):
        key = None
        if c + 1 < n:
            h = tuple(direction(r, c, False) for r in range(3))
            if all(
                (direction(r, c, True) != direction(r, c + 1, True))
                == (h[r] == h[r + 1])
                for r in range(2)
            ):
                key = h
        if key == previous:
            continue
        if previous is not None:
            length = c - start + 1
            k = n - length
            upper, lower = (direction(r, start, True) for r in (0, 1))
            if previous[0] != previous[1] != previous[2]:
                mode = "ordered" if upper == lower else "outer"
                limit = 3 * k + 3 if mode == "ordered" else 12 * k + 4
            else:
                mode = "packets"
                limit = 12 * k + 29
            kept = length if length <= limit else limit - (limit - length) % 2
            score = (k + kept, mode != "ordered", -length)
            if score < best:
                best = score
                chosen = (start, length, previous, upper, mode)
        previous = key
        start = c
    width = best[0]
    first, length, directions, top_first, mode = chosen
    outer_forward = directions[0] if directions else False
    if width == n:
        return Reduction(
            n, bits, first, length, n, outer_forward, top_first, directions, mode
        )
    extra = n - width
    labels = []
    for a, _, page in hinges(3, width):
        row, col = divmod(a, width)
        source = col if col <= first else col + extra
        forward = direction(row, source, page >= 2)
        labels.append(str(int(not forward) ^ ((row + col) % 2)))
    return Reduction(
        width,
        "".join(labels),
        first,
        length,
        n,
        outer_forward,
        top_first,
        directions,
        mode,
    )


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
    check_all_directions()
    if solver:
        check_completions(solver)


def check_all_directions():
    from longitudinal_code import directed_hinges, order_labels, solve, valid_order

    for h in product((False, True), repeat=3):
        for rungs in product((False, True), repeat=2):
            for n in (55, 56):
                base = homogeneous_order(n, h, rungs)
                labels = order_labels(n, base)
                assert valid_order(base, directed_hinges(n, labels))
                rec = reduce_run(n, labels)
                assert rec.length == n and rec.width < n
                for order in (solve(n, labels), rec.lift(solve(rec.width, rec.labels))):
                    assert sorted(order) == list(range(3 * n)) and valid_order(
                        order, directed_hinges(n, labels)
                    )
                # Add an outside cell next to its row's final cell. Opposite
                # copy orders on neighboring rows preserve both transverse pages.
                m = n + 1
                extended = []
                for v in base:
                    r, c = divmod(v, n)
                    first = r * m + c
                    if c == n - 1:
                        pair = (first, first + 1)
                        extended.extend(
                            pair if (r % 2 == 0) != h[0] else reversed(pair)
                        )
                    else:
                        extended.append(first)
                bits = order_labels(m, extended)
                assert valid_order(extended, directed_hinges(m, bits))
                kernel = reduce_run(m, bits)
                assert kernel.length == n and kernel.width < m
                # Produce the same explicit outside attachment on the short
                # instance, then pass it through the actual lifting routine.
                small = kernel.width - 1
                short_core = homogeneous_order(small, h, rungs)
                short = []
                for v in short_core:
                    r, c = divmod(v, small)
                    first = r * kernel.width + c
                    if c == small - 1:
                        pair = (first, first + 1)
                        short.extend(pair if (r % 2 == 0) != h[0] else reversed(pair))
                    else:
                        short.append(first)
                assert valid_order(short, directed_hinges(kernel.width, kernel.labels))
                full = kernel.lift(short)
                assert sorted(full) == list(range(3 * m)) and valid_order(
                    full, directed_hinges(m, bits)
                )
    print(
        "All 32 homogeneous templates checked at two parities, alone and with an outside column."
    )

    # In this stack the A and C gaps free of the other row have opposite
    # physical parities. Shortening the two rows at different gaps is essential.
    n = 10
    interleaved = []
    for c in range(0, n, 2):
        interleaved.extend((c, 2 * n + c, 2 * n + c + 1, c + 1))
    interleaved.extend(n + c for c in reversed(range(n)))
    bits = order_labels(n, interleaved)
    assert valid_order(interleaved, directed_hinges(n, bits))
    rank = {v: i for i, v in enumerate(interleaved)}
    assert all(
        abs(rank[c] - rank[c + 1]) > 1 or abs(rank[2 * n + c] - rank[2 * n + c + 1]) > 1
        for c in range(1, n - 2)
    )
    removed = (1, 1, 2)
    shortened = []
    for v in interleaved:
        r, c = divmod(v, n)
        if c not in (removed[r], removed[r] + 1):
            shortened.append(r * (n - 2) + c - (2 if c > removed[r] else 0))
    target = homogeneous_order(n - 2, (True, False, True), (True, False))
    assert valid_order(shortened, directed_hinges(n - 2, order_labels(n - 2, target)))
    print("Verified staggered deletions on interleaved outer rows.")


def check_completions(solver):
    import random
    import subprocess
    import tempfile
    from pathlib import Path

    from asymmetric_capped import OrderCNF
    from closure import problem
    from longitudinal_code import directed_hinges, order_labels, valid_order

    rng = random.Random(20261202)
    results = {10: 0, 20: 0}
    scratch = Path(__file__).with_name("lean") / ".build"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as d:
        cnf = Path(d) / "grid.cnf"
        cases = [
            (
                left,
                right,
                3 * (left + right) + 8,
                (forward, not forward, forward),
                (top, top),
            )
            for left, right, top, forward in product(
                (0, 2), (1, 2), (False, True), (False, True)
            )
        ]
        cases.extend(
            (
                (0, 1, 47, (True, True, True), (True, False)),
                (1, 0, 48, (True, True, False), (True, True)),
                (1, 1, 59, (False, True, True), (False, True)),
                (1, 1, 36, (True, False, True), (True, False)),
            )
        )
        for left, right, t, h, rungs in cases:
            n = left + t + right
            edges = list(hinges(3, n))
            base = order_labels(n, homogeneous_order(n, h, rungs))
            bits = {
                (a, b): int(label) for (a, b, _), label in zip(edges, base, strict=True)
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
