"""Check the same simple rejection-rank rule at four adjacent pairs."""

from fractions import Fraction as Q
import json
from pathlib import Path
from runpy import run_path


DIRECTORY = Path(__file__).resolve().parent
CUTS = DIRECTORY.parents[1]
PROBLEM = CUTS.parent
K = 2
DUAL_SCALE = 10**12
BOX_SCALE = 10**9
MARGIN = Q(1, 2500)
TARGETS = {8: Q('0.8715'), 9: Q('0.8678'), 10: Q('0.8647'), 11: Q('0.86217')}
DOUBLING_FAILURE = {8: Q(1, 4), 11: Q(4, 25)}


def coordinate_box(size, cuts, multipliers):
    assert len(multipliers) == 2 * size
    bounds = []
    for row_number, weights in enumerate(multipliers):
        coordinate, side = divmod(row_number, 2)
        assert len(weights) == len(cuts)
        assert all(type(weight) is int and weight >= 0 for weight in weights)
        residual = [Q(0)] * size
        residual[coordinate] = Q(1 if side == 0 else -1)
        bound = Q(0)
        for weight, (rhs, coefficients) in zip(weights, cuts):
            if weight:
                factor = Q(weight, DUAL_SCALE)
                bound += factor * rhs
                for index, coefficient in coefficients:
                    residual[index] -= factor * coefficient
        bounds.append(bound + sum(min(0, coefficient) for coefficient in residual))
    return [(max(Q(0), Q(lower * BOX_SCALE // 1, BOX_SCALE)),
             min(Q(1), Q(-(negative_upper * BOX_SCALE // 1), BOX_SCALE)))
            for lower, negative_upper in zip(bounds[::2], bounds[1::2])]


def project(box, m, ratio):
    # Unnormalized weight ratio on rank two, and weight one on each other rank.
    rows = []
    for a in range(K):
        short = []
        for b in range(1, m):
            probability = (b + (ratio - 1 if b >= 2 else 0)) / (m - 1 + ratio)
            left = box[a * m + b - 1]
            right = box[a * m + b]
            short.append(tuple((1 - probability) * x + probability * y
                               for x, y in zip(left, right)))
        rows.append(short)
    return rows


def coverage_terms(rows, upper=False):
    m = len(rows[0])

    def coordinate(a, b):
        if a == 0 or b == m + 1:
            return Q(1), Q(1)
        if b == 0:
            return Q(0), Q(0)
        return rows[a - 1][b - 1]

    terms = []
    positive_end, negative_end = (1, 0) if upper else (0, 1)
    for a in range(K):
        for b in range(m + 1):
            previous = coordinate(a + 1, b)[negative_end]
            selected = max(0, coordinate(a + 1, b + 1)[positive_end] - previous)
            visiting = selected if b == m else max(
                0, coordinate(a, b + 1)[positive_end] - previous
            )
            terms.append((selected, visiting))
    return terms


def affine_lines(terms):
    endpoints = sorted({Q(0), Q(1)} | {y / v for y, v in terms if 0 < y < v})
    for low, high in zip(endpoints, endpoints[1:]):
        q = (low + high) / 2
        yield (sum(y for y, v in terms if y <= q * v),
               sum(v for y, v in terms if y > q * v))


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    records = json.loads((DIRECTORY / "certificates.json").read_text())
    assert [item["horizon"] for item in records] == [8, 9, 10, 11]
    beta = run_path(str(PROBLEM / "extremal" / "beta-potentials" / "verify.py"))
    game = run_path(str(CUTS / "finite-search" / "search.py"))
    separation = run_path(str(CUTS / "separation.py"))

    for item in records:
        n = item["horizon"]
        m = n - K
        lower, upper = beta["bounds"]({"k": K, "m": m, "x": item["potential"]})
        assert 0 < lower <= upper < 1
        cuts = []
        for q_string, word in item["cuts"]:
            q = Q(q_string)
            assert 0 < q <= 1
            constant, coefficients = game["affine_cut"](K, m, word, q)
            cuts.append((lower * game["benchmark"](K, n, q) - constant, coefficients))

        box = coordinate_box(K * m, cuts, item["coordinate_multipliers"])
        assert all(0 <= lo <= hi <= 1 and hi - lo < Q(1, 10**5)
                   for lo, hi in box)
        terms = coverage_terms(project(box, m, Q(3, 2)))
        benchmark = separation["capped_binomial"](n - 1, K)
        target = TARGETS[n]
        assert target >= upper + MARGIN
        assert all(separation["nonnegative_slack"](line, benchmark, target)
                   for line in affine_lines(terms))
        print(f"N={n}: full coverage exceeds the long ratio by at least {MARGIN}.")
        if n in DOUBLING_FAILURE:
            q = DOUBLING_FAILURE[n]
            upper_terms = coverage_terms(project(box, m, Q(2)), upper=True)
            coverage = sum(min(y, q * v) for y, v in upper_terms)
            assert coverage < lower * game["benchmark"](K, n - 1, q)
            print(f"N={n}: doubling rank two fails at q={q}.")



if __name__ == "__main__":
    main()
