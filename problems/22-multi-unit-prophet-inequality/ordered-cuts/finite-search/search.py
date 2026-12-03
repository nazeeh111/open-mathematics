"""Discover and replay rational ordered-cut bounds for finite prophet games."""

import argparse
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path


@lru_cache(maxsize=65_536)
def binomial_prefix(n, j, q):
    return sum(comb(n, i) * q**i * (1 - q)**(n - i) for i in range(j + 1))


@lru_cache(maxsize=65_536)
def benchmark(k, n, q):
    return k - sum(
        (k - i) * comb(n, i) * q**i * (1 - q)**(n - i)
        for i in range(k)
    )


def shortest(k, m, x, q, path=False):
    # Initial axes have zero cost. Selection and rejection steps are 1 and 0.
    previous = [0] * (m + 1)
    parents = bytearray(k * m) if path else None
    for a in range(k):
        current = [0]
        for b in range(m):
            index = a * m + b
            selection = previous[b + 1] + (1 - q) * x[index]
            rejection = current[b] + q * (1 - x[index])
            choose_selection = selection <= rejection
            current.append(selection if choose_selection else rejection)
            if path:
                parents[index] = int(choose_selection)
        previous = current
    value = k * q + previous[-1]
    if not path:
        return value
    a, b = k, m
    reversed_word = []
    while a and b:
        selection = parents[(a - 1) * m + b - 1]
        reversed_word.append(str(selection))
        a -= selection
        b -= 1 - selection
    reversed_word.extend("1" * a + "0" * b)
    return value, "".join(reversed(reversed_word))


def affine_cut(k, m, word, q):
    if len(word) != k + m or word.count("1") != k or word.count("0") != m:
        raise ValueError("invalid comparator")
    a = b = 0
    constant = k * q
    coefficients = []
    for step in word:
        selection = step == "1"
        a += selection
        b += not selection
        if a and b:
            coefficients.append(((a - 1) * m + b - 1, int(selection) - q))
            if not selection:
                constant += q
    return constant, coefficients


def dual_upper(k, n, dual):
    """Maximize the dual's expected normalized cut over every monotone array."""
    m = n - k
    weights = [0] * (k * m)
    constant = 0
    if sum(weight for _, _, weight in dual) != 1:
        raise ValueError("dual weights do not sum to one")
    for q, word, weight in dual:
        if not 0 < q <= 1 or weight <= 0:
            raise ValueError("invalid dual layer or weight")
        normalizer = weight / benchmark(k, n, q)
        offset, coefficients = affine_cut(k, m, word, q)
        constant += normalizer * offset
        for index, coefficient in coefficients:
            weights[index] += normalizer * coefficient

    # For a selection step with b prior rejections, this row of a 0-1
    # comparison array contains b leading zeroes and then only ones.
    previous = [0] * (m + 1)
    for a in range(k):
        suffix = [0] * (m + 1)
        for b in range(m - 1, -1, -1):
            suffix[b] = suffix[b + 1] + weights[a * m + b]
        current = [previous[0] + suffix[0]]
        for b in range(1, m + 1):
            current.append(max(current[b - 1], previous[b] + suffix[b]))
        previous = current
    return constant + previous[m]


def primal_intervals(k, n, x, grid):
    m = n - k
    if len(x) != k * m or any(not 0 <= v <= 1 for v in x):
        raise ValueError("invalid primal rectangle")
    for a in range(k):
        for b in range(m):
            index = a * m + b
            if (a and x[index] > x[index - m]) or (b and x[index] < x[index - 1]):
                raise ValueError("primal rectangle must decrease in rows and increase in columns")
    if not grid or grid[-1] != 1 or not 0 < grid[0] or any(
        a >= b for a, b in zip(grid, grid[1:])
    ):
        raise ValueError("expected a strictly increasing positive grid ending at one")

    left = Q(0)
    left_value = shortest(k, m, x, left)
    bounds = []
    for right in grid:
        right_value = shortest(k, m, x, right)
        # The origin needs a tangent through (0, 0) in case shortest(0)=0.
        center = (left + right) / 2 if left else Q(0)
        height = benchmark(k, n, center)
        slope = n * binomial_prefix(n - 1, k - 1, center)
        tangent_right = height + slope * (right - center)
        lower = right_value / tangent_right
        if left:
            tangent_left = height + slope * (left - center)
            lower = min(lower, left_value / tangent_left)
        bounds.append((lower, left, right))
        left, left_value = right, right_value
    return bounds


def round_rectangle(k, m, values, scale):
    result = []
    for a in range(k):
        for b in range(m):
            index = a * m + b
            lower = result[index - 1] if b else 0
            upper = result[index - m] if a else scale
            result.append(min(upper, max(lower, round(values[index] * scale))))
    return result


def round_weights(weights, scale):
    rounded = [max(0, round(float(weight) * scale)) for weight in weights]
    index = max(range(len(rounded)), key=rounded.__getitem__)
    rounded[index] += scale - sum(rounded)
    if rounded[index] <= 0:
        raise RuntimeError("cannot round dual weights at the selected precision")
    return rounded


def solve_grid(k, n, grid, cuts, estimate, passes):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    m = n - k
    dimensions = k * m
    layers = [(q, float(q), float(benchmark(k, n, q))) for q in grid]
    for q, query, _ in layers:
        _, word = shortest(k, m, estimate, query, path=True)
        cuts.setdefault((q, word), None)

    for iteration in range(passes):
        rows, columns, values, right = [], [], [], []

        def row(coefficients, offset):
            for index, coefficient in coefficients:
                rows.append(len(right))
                columns.append(index)
                values.append(float(coefficient))
            right.append(float(offset))

        for q, word in cuts:
            constant, coefficients = affine_cut(k, m, word, float(q))
            cap = float(benchmark(k, n, q))
            row([(index, -coefficient / cap) for index, coefficient in coefficients]
                + [(dimensions, 1)], constant / cap)
        for a in range(k):
            for b in range(m):
                index = a * m + b
                if a:
                    row([(index, 1), (index - m, -1)], 0)
                if b:
                    row([(index - 1, 1), (index, -1)], 0)

        matrix = coo_matrix((values, (rows, columns)), shape=(len(right), dimensions + 1)).tocsr()
        objective = np.zeros(dimensions + 1)
        objective[-1] = -1
        result = linprog(
            objective,
            A_ub=matrix,
            b_ub=right,
            bounds=[(0, 1)] * dimensions + [(None, None)],
            options={"primal_feasibility_tolerance": 1e-9},
            method="highs",
        )
        if not result.success:
            raise RuntimeError(result.message)
        estimate, ratio = result.x[:-1], result.x[-1]
        dual = list(zip(cuts, -result.ineqlin.marginals[:len(cuts)]))
        violations = []
        for q, query, cap in layers:
            value, word = shortest(k, m, estimate, query, path=True)
            if value < (ratio - 1e-8) * cap and (q, word) not in cuts:
                violations.append((q, word))
        if not violations or iteration + 1 == passes:
            return estimate, dual
        cuts.update((cut, None) for cut in violations)
    raise RuntimeError("expected at least one cutting-plane pass")


def discover(k, n, grid_size, scale, refinements, passes, tolerance):
    if not (
        1 <= k < n and grid_size >= 2 and scale >= 2 and refinements >= 0
        and passes >= 1 and tolerance > 0
    ):
        raise ValueError("invalid discovery parameters")
    m = n - k
    cuts = {}
    estimate = [0.5] * (k * m)
    grid = [Q(1, n * grid_size**2)] + [Q(i, grid_size) for i in range(1, grid_size + 1)]
    best = None
    for iteration in range(refinements + 1):
        estimate, floating_dual = solve_grid(k, n, grid, cuts, estimate, passes)
        x_units = round_rectangle(k, m, estimate, scale)
        dual_units = round_weights([w for _, w in floating_dual], scale)
        dual = [
            (q, word, Q(w, scale))
            for ((q, word), _), w in zip(floating_dual, dual_units)
            if w
        ]
        upper = dual_upper(k, n, dual)
        intervals = primal_intervals(k, n, [Q(x, scale) for x in x_units], grid)
        lower = min(bound for bound, _, _ in intervals)
        certificate = {
            "k": k,
            "n": n,
            "scale": scale,
            "primal": x_units,
            "grid": [str(q) for q in grid],
            "dual": [[str(q), word, int(w * scale)] for q, word, w in dual],
        }
        if best is None or upper - lower < best[0]:
            best = upper - lower, certificate
        if upper - lower <= tolerance or iteration == refinements:
            return best[1]
        midpoints = [(left + right) / 2 for bound, left, right in intervals if upper - bound > tolerance]
        grid = sorted(set(grid + midpoints))
    raise RuntimeError("unreachable discovery state")


def replay(certificate):
    k, n, scale = (certificate[key] for key in ("k", "n", "scale"))
    if not all(type(x) is int for x in (k, n, scale)) or not 1 <= k < n or scale < 1:
        raise ValueError("invalid certificate parameters")
    if not all(type(value) is int for value in certificate["primal"]):
        raise ValueError("primal entries must be integers")
    x = [Q(value, scale) for value in certificate["primal"]]
    grid = [Q(value) for value in certificate["grid"]]
    dual = [(Q(q), word, Q(weight, scale)) for q, word, weight in certificate["dual"]]
    lower = min(bound for bound, _, _ in primal_intervals(k, n, x, grid))
    upper = dual_upper(k, n, dual)
    if lower > upper:
        raise ValueError("inconsistent certificate")
    return k, n, lower, upper


def decimal_outward(value, digits=9, upward=False):
    unit = 10**digits
    quotient, remainder = divmod(value.numerator * unit, value.denominator)
    quotient += upward and remainder != 0
    whole, decimals = divmod(quotient, unit)
    return f"{whole}.{decimals:0{digits}d}"


def print_bounds(bounds):
    k, n, lower, upper = bounds
    upper_display = decimal_outward(upper, upward=True)
    print(f"val({k},{n}) in [{decimal_outward(lower)}, {upper_display}]")
    print(f"Certified interval width at most {decimal_outward(upper - lower, upward=True)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)

    make = commands.add_parser("discover")
    make.add_argument("k", type=int)
    make.add_argument("n", type=int)
    make.add_argument("output", type=Path)
    make.add_argument("--grid-size", type=int, default=24)
    make.add_argument("--scale", type=int, default=10**9)
    make.add_argument("--refinements", type=int, default=5)
    make.add_argument("--passes", type=int, default=80)
    make.add_argument("--tolerance", type=Q, default=Q(1, 10**5))

    check = commands.add_parser("replay")
    check.add_argument("certificate", type=Path)

    compare = commands.add_parser("compare")
    compare.add_argument("short", type=Path)
    compare.add_argument("long", type=Path)

    args = parser.parse_args()
    if args.command == "discover":
        certificate = discover(
            args.k, args.n, args.grid_size, args.scale, args.refinements, args.passes, args.tolerance,
        )
        bounds = replay(certificate)
        args.output.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
        print_bounds(bounds)
    elif args.command == "replay":
        print_bounds(replay(json.loads(args.certificate.read_text())))
    else:
        short = replay(json.loads(args.short.read_text()))
        long = replay(json.loads(args.long.read_text()))
        if short[0] != long[0] or long[1] != short[1] + 1:
            raise ValueError("expected the same capacity and adjacent horizons")
        if long[2] > short[3]:
            print(f"Strict adjacent-horizon violation certified. Gap at least {decimal_outward(long[2] - short[3], digits=15)}.")
        elif short[2] > long[3]:
            print(f"Strict adjacent decrease certified. Gap at least {decimal_outward(short[2] - long[3], digits=15)}.")
        else:
            print("Intervals overlap. No strict ordering certified.")


if __name__ == "__main__":
    main()
