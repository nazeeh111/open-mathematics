"""Solve and verify the signed rational comparison relaxation for a 3-row map."""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from closure import problem


SEED_OBSTRUCTIONS = (
    "001010000111101000010000110",
    "0101101111000001000110010111110011100",
)
EXCLUSIONS = Path(__file__).with_name("signed_lp_exclusions.json")


SPLIT_OBSTRUCTION = "10001001011010011000010110110101001001001000010101000101101101"


def dimensions(labels):
    width, extra = divmod(len(labels) + 3, 5)
    if extra or not width or set(labels) - {"0", "1"}:
        raise ValueError("expected a 5n-3 bit label string with n at least one")
    return width


def verify_witness(labels, comparisons):
    """Check the upper triangle with exact arithmetic, independent of Z3."""
    width = dimensions(labels)
    cells = range(3 * width)
    values = {
        pair: Fraction(value)
        for pair, value in zip(combinations(cells, 2), comparisons, strict=True)
    }

    def x(a, b):
        return values[a, b] if a < b else 1 - values[b, a]

    directed, same_page = problem(width, labels)
    if any(not 0 <= value <= 1 for value in values.values()):
        raise ValueError("comparison outside [0,1]")
    if any(x(a, b) != 1 for a, b, _ in directed):
        raise ValueError("crease direction not fixed to one")
    if any(not 1 <= x(a, b) + x(b, c) + x(c, a) <= 2
           for a, b, c in combinations(cells, 3)):
        raise ValueError("triangle bound violated")
    if any(x(a, c) - x(b, c) - x(a, d) + x(b, d) != 0
           for a, b, c, d in same_page):
        raise ValueError("signed same-page equation violated")


def solve(labels, denominator=None):
    """Return exact upper-triangle comparisons, or None if infeasible.

    With a denominator D, all comparisons are multiples of 1/D. By default
    Z3 solves the unscaled system over exact rationals.
    """
    import z3

    if denominator is not None and denominator < 1:
        raise ValueError("denominator must be positive")
    width = dimensions(labels)
    cells = range(3 * width)
    scale = denominator or 1
    variable = z3.Real if denominator is None else z3.Int
    values = {(a, b): variable(f"x{a}_{b}") for a, b in combinations(cells, 2)}
    solver = z3.SolverFor("QF_LRA" if denominator is None else "QF_LIA")

    def x(a, b):
        return values[a, b] if a < b else scale - values[b, a]

    directed, same_page = problem(width, labels)
    for value in values.values():
        solver.add(value >= 0, value <= scale)
    for a, b, _ in directed:
        solver.add(x(a, b) == scale)
    for a, b, c in combinations(cells, 3):
        cycle = x(a, b) + x(b, c) + x(c, a)
        solver.add(cycle >= scale, cycle <= 2 * scale)
    for a, b, c, d in same_page:
        solver.add(x(a, c) - x(b, c) - x(a, d) + x(b, d) == 0)

    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError(f"solver returned {status}: {solver.reason_unknown()}")
    model = solver.model()
    entries = tuple(model.eval(value) for value in values.values())
    if denominator is None:
        result = tuple(Fraction(v.numerator_as_long(), v.denominator_as_long()) for v in entries)
    else:
        result = tuple(Fraction(v.as_long(), denominator) for v in entries)
    verify_witness(labels, result)
    return result


def inequalities(labels):
    """Enumerate Ax <= b rows in the exclusion certificate's ID order.

    IDs start at zero. Pairs and triples are lexicographic. Bounds are
    upper then lower. Each orientation equation contributes its displayed
    inequality then its negation, with hinge and hinge-pair order from
    problem(). Reverse comparisons are substituted as 1-x.
    """
    width = dimensions(labels)
    cells = range(3 * width)
    directed, same_page = problem(width, labels)

    def row(terms, rhs, sign=1):
        coefficients = defaultdict(int)
        rhs *= sign
        for a, b, value in terms:
            value *= sign
            if a < b:
                coefficients[a, b] += value
            else:
                coefficients[b, a] -= value
                rhs -= value
        return dict(coefficients), rhs

    for a, b in combinations(cells, 2):
        yield row(((a, b, 1),), 1)
        yield row(((a, b, 1),), 0, -1)
    for a, b, _ in directed:
        yield row(((a, b, 1),), 1)
        yield row(((a, b, 1),), 1, -1)
    for a, b, c in combinations(cells, 3):
        cycle = ((a, b, 1), (b, c, 1), (c, a, 1))
        yield row(cycle, 2)
        yield row(cycle, 1, -1)
    for a, b, c, d in same_page:
        terms = ((a, c, 1), (b, c, -1), (a, d, -1), (b, d, 1))
        yield row(terms, 0)
        yield row(terms, 0, -1)


def verify_exclusions():
    """Check the supplied Farkas multipliers give 0 <= -1 for each seed.

    To generate a new certificate, track inequalities with Z3, then solve
    y >= 0, y^T A = 0, y^T b = -1 on an infeasible core.
    """
    certificates = json.loads(EXCLUSIONS.read_text())
    if tuple(entry["labels"] for entry in certificates) != (*SEED_OBSTRUCTIONS, SPLIT_OBSTRUCTION):
        raise ValueError("unexpected exclusion fixtures")
    for certificate in certificates:
        labels = certificate["labels"]
        rows = list(inequalities(labels))
        combined = defaultdict(Fraction)
        constant = Fraction(0)
        for key, value in certificate["multipliers"].items():
            index, weight = int(key), Fraction(value)
            if not 0 <= index < len(rows) or weight <= 0:
                raise ValueError("invalid Farkas row ID or multiplier")
            coefficients, rhs = rows[index]
            constant += weight * rhs
            for pair, coefficient in coefficients.items():
                combined[pair] += weight * coefficient
        if any(combined.values()) or constant != -1:
            raise ValueError("Farkas combination does not establish 0 <= -1")
        print(f"Width {dimensions(labels)}: verified {len(certificate['multipliers'])} Farkas multipliers.")


def check():
    from orientation_profiles import encode, obstruction

    verify_exclusions()
    foldable = encode((False, False), (False,))
    for denominator in (None, 2):
        assert solve(foldable, denominator) is not None
        for labels in SEED_OBSTRUCTIONS:
            assert solve(labels, denominator) is None
    print("Width-six and width-eight obstruction LPs are infeasible over the rationals and half-integers.")

    for length in range(2, 7):
        profile = (False,) + (True,) * length + (False,)
        labels = encode(profile, obstruction(profile))
        assert solve(labels) is None
    print("The standard internal-run obstruction LPs are infeasible for run lengths 2 through 6.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("labels", nargs="?", help="the 5n-3 physical crease labels")
    parser.add_argument("--denominator", type=int, help="restrict comparisons to multiples of 1/D")
    parser.add_argument("--verify", type=Path, help="verify a JSON witness without importing Z3")
    parser.add_argument("--verify-exclusions", action="store_true",
                        help="replay both rational exclusion certificates without importing Z3")
    parser.add_argument("--check", action="store_true", help="replay the bounded reference fixtures")
    args = parser.parse_args()
    if sum((args.labels is not None, args.verify is not None, args.verify_exclusions, args.check)) != 1:
        parser.error("choose a label string, --verify, --verify-exclusions, or --check")
    if args.denominator is not None and args.labels is None:
        parser.error("--denominator requires a label string")

    try:
        if args.verify is not None:
            witness = json.loads(args.verify.read_text())
            verify_witness(witness["labels"], witness["upper_triangle"])
            print("Verified exact comparison witness.")
        elif args.verify_exclusions:
            verify_exclusions()
        elif args.check:
            check()
        else:
            values = solve(args.labels, args.denominator)
            if values is None:
                print("infeasible")
            else:
                print(json.dumps({
                    "labels": args.labels,
                    "upper_triangle": list(map(str, values)),
                }))
    except ModuleNotFoundError as error:
        if error.name != "z3":
            raise
        parser.error("the solver requires z3-solver")


if __name__ == "__main__":
    main()
