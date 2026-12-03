"""Check a fixed rejection-rank repair for every optimal nine-draw flow."""

from fractions import Fraction as Q
import json
from pathlib import Path
from runpy import run_path


DIRECTORY = Path(__file__).resolve().parent
CUTS = DIRECTORY.parent
PROBLEM = CUTS.parent
K = 2
N = 9
M = N - K
SIZE = K * M
RANK_SCALE = 10**6
MULTIPLIER_SCALE = 10**12
TARGET = Q(87, 100)
SIMPLE_TARGET = Q(217, 250)
SIMPLE_WEIGHTS = [125000, 250000, 125000, 125000, 125000, 125000, 125000]


def coordinate_box(rows, multipliers):
    """Enclose each race coordinate by supporting cut combinations."""
    assert len(multipliers) == 2 * SIZE
    bounds = []
    for index, integers in enumerate(multipliers):
        coordinate, side = divmod(index, 2)
        sign = 1 if side == 0 else -1
        assert len(integers) == len(rows)
        assert all(type(weight) is int and weight >= 0 for weight in integers)
        residual = [Q(sign if j == coordinate else 0) for j in range(SIZE)]
        bound = Q(0)
        for weight, (rhs, coefficients) in zip(integers, rows):
            if weight:
                scale = Q(weight, MULTIPLIER_SCALE)
                bound += scale * rhs
                for coordinate_index, coefficient in coefficients:
                    residual[coordinate_index] -= scale * coefficient
        bounds.append(bound + sum(min(0, coefficient) for coefficient in residual))
    return [(max(Q(0), lo), min(Q(1), -neg_hi))
            for lo, neg_hi in zip(bounds[::2], bounds[1::2])]


def project(box, rank_weights):
    """Cumulative rank weights interpolate adjacent long race coordinates."""
    assert len(rank_weights) == M
    assert all(type(weight) is int and weight >= 0 for weight in rank_weights)
    assert sum(rank_weights) == RANK_SCALE
    short = []
    for a in range(K):
        row = []
        cumulative = 0
        for b in range(M - 1):
            cumulative += rank_weights[b]
            mix = Q(cumulative, RANK_SCALE)
            left, right = box[a * M + b:a * M + b + 2]
            row.append(tuple((1 - mix) * x + mix * y for x, y in zip(left, right)))
        short.append(row)
    return short


def coverage_lower(rows):
    """Return lower bounds on (selection mass, visit mass) for live cells."""
    short_m = M - 1
    assert all(len(row) == short_m for row in rows)

    def coordinate(a, b):
        if a == 0 or b == short_m + 1:
            return Q(1), Q(1)
        if b == 0:
            return Q(0), Q(0)
        return rows[a - 1][b - 1]

    terms = []
    for a in range(K):
        for b in range(short_m + 1):
            previous = coordinate(a + 1, b)[1]
            next_selection = coordinate(a + 1, b + 1)[0]
            selected = max(Q(0), next_selection - previous)
            if b == short_m:
                visiting = selected
            else:
                visiting = max(Q(0), coordinate(a, b + 1)[0] - previous)
            terms.append((selected, visiting))
    return terms


def certify_coverage(terms, target, separation):
    """Check all layers using the affine pieces of the lower coverage."""
    endpoints = sorted({Q(0), Q(1)} | {
        y / x for y, x in terms if 0 < y < x
    })
    benchmark = separation["capped_binomial"](N - 1, K)
    lines = set()
    for left, right in zip(endpoints, endpoints[1:]):
        q = (left + right) / 2
        intercept = sum(y for y, x in terms if y <= q * x)
        slope = sum(x for y, x in terms if y > q * x)
        lines.add((intercept, slope))
    assert all(separation["nonnegative_slack"](line, benchmark, target)
               for line in lines)
    return len(lines)


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    data = json.loads((DIRECTORY / "certificate.json").read_text())
    potential = run_path(str(PROBLEM / "extremal" / "beta-potentials" / "verify.py"))
    cut_game = run_path(str(CUTS / "finite-search" / "search.py"))
    separation = run_path(str(CUTS / "separation.py"))
    lower, upper = potential["bounds"]({"k": K, "m": M, "x": data["potential"]})
    assert Q(86736, 100000) < lower <= upper < Q(868, 1000) < TARGET

    rows = []
    for q_string, word in data["cuts"]:
        q = Q(q_string)
        assert 0 < q <= 1
        constant, coefficients = cut_game["affine_cut"](K, M, word, q)
        rhs = lower * cut_game["benchmark"](K, N, q) - constant
        rows.append((rhs, coefficients))
    box = coordinate_box(rows, data["coordinate_multipliers"])
    assert all(Q(0) <= lo <= hi <= 1 and hi - lo < Q(1, 10**5)
               for lo, hi in box)
    terms = coverage_lower(project(box, data["rank_weights"]))
    line_count = certify_coverage(terms, TARGET, separation)
    simple_terms = coverage_lower(project(box, SIMPLE_WEIGHTS))
    simple_count = certify_coverage(simple_terms, SIMPLE_TARGET, separation)
    print(f"Verified all {line_count} coverage pieces at ratio {TARGET}.")
    print(f"Verified {simple_count} coverage pieces at {SIMPLE_TARGET} by doubling rank two.")
    print(f"Every optimal nine-draw flow projects above its ratio (< {float(upper):.9f}).")


if __name__ == "__main__":
    main()
