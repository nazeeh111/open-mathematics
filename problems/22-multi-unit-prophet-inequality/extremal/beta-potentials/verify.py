"""Exact primal and supporting-plane bounds for the beta potential."""

import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path


def model(k, m):
    cells = [(j, b) for j in range(1, k + 1) for b in range(1, m + 1)]
    indices = {cell: i for i, cell in enumerate(cells, 1)}
    size = len(cells) + 1

    def vector(j, b):
        v = [0] * size
        if j:
            if not b:
                v[0] = j
            else:
                v[indices[j, b]] = 1
        return tuple(v)

    def sub(a, b):
        return tuple(x - y for x, y in zip(a, b))

    zero = vector(0, 0)
    lines = [(vector(1, 0), zero)]
    constraints = []
    for j, b in cells:
        v, r, a = vector(j, b), vector(j, b - 1), vector(j - 1, b)
        h, d = sub(v, r), sub(r, a)
        lines.append((h, d))
        constraints.extend(
            (tuple(-x for x in h), tuple(-x for x in d), sub(vector(1, 0), sub(v, a)))
        )
    return lines, constraints


def hull(lines):
    stack = []
    for a, b, index in sorted(lines, key=lambda item: (-item[1], item[0], item[2])):
        if stack and b == stack[-1][1]:
            continue
        start = None
        while stack:
            c, d, _, old = stack[-1]
            start = (a - c) / (d - b)
            if old is None or start > old:
                break
            stack.pop()
        stack.append((a, b, index, start if stack else None))
    for i, (_, _, index, start) in enumerate(stack):
        left = max(0, start) if start is not None else 0
        right = min(1, stack[i + 1][3]) if i + 1 < len(stack) else 1
        if right > left:
            yield index, left, right


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cdf(k, m, p):
    n = k + m - 1
    return sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(k, n + 1))


def evaluate(k, m, x, lines):
    numeric = [(dot(a, x), dot(b, x), i) for i, (a, b) in enumerate(lines)]
    grad = [0] * len(x)
    for i, left, right in hull(numeric):
        mass = cdf(k, m, right) - cdf(k, m, left)
        moment = Q(k, k + m) * (cdf(k + 1, m, right) - cdf(k + 1, m, left))
        a, b = lines[i]
        for j, (aj, bj) in enumerate(zip(a, b)):
            grad[j] += (k + m) * (aj * mass + bj * moment)
    return dot(grad, x), grad


def bounds(entry):
    k, m = entry["k"], entry["m"]
    if type(k) is not int or type(m) is not int or min(k, m) < 1:
        raise ValueError("positive integer dimensions required")
    lines, rows = model(k, m)
    x = list(map(Q, entry["x"]))
    ceilings = [Q(1, k)] + [Q(1)] * (k * m)
    if (
        len(x) != len(ceilings)
        or x[-1] != 1
        or any(not 0 <= a <= b for a, b in zip(x, ceilings))
    ):
        raise ValueError("invalid primal variable bounds")
    if any(dot(row, x) > 0 for row in rows):
        raise ValueError("infeasible primal")
    value, grad = evaluate(k, m, x, lines)
    dual = list(map(Q, entry.get("dual", [0] * len(rows))))
    if len(dual) != len(rows) or min(dual) < 0:
        raise ValueError("invalid supporting-plane multipliers")
    residual = [
        g - sum(y * row[i] for y, row in zip(dual, rows)) for i, g in enumerate(grad)
    ]
    upper = residual[-1] + sum(
        max(0, g) * u for g, u in zip(residual[:-1], ceilings[:-1])
    )
    if not 0 < value <= upper:
        raise ValueError("inconsistent objective bounds")
    return 1 / upper, 1 / value


def discover(k, m, warm=None):
    import numpy as np
    from scipy.optimize import linprog, minimize
    from scipy.special import betainc

    lines, rows = model(k, m)
    limits = [(0, 1 / k)] + [(0, 1)] * (k * m - 1) + [(1, 1)]
    A = np.array(rows)
    start = linprog(
        np.zeros(len(limits)),
        A_ub=A,
        b_ub=np.zeros(len(rows)),
        bounds=limits,
        method="highs",
    )
    if not start.success:
        raise RuntimeError(start.message)
    aa = np.array([a for a, b in lines])
    bb = np.array([b for a, b in lines])

    def obj(x):
        grad = np.zeros(len(x))
        numeric = [(a, b, i) for i, (a, b) in enumerate(zip(aa @ x, bb @ x))]
        for i, l, r in hull(numeric):
            mass = betainc(k, m, r) - betainc(k, m, l)
            moment = k / (k + m) * (betainc(k + 1, m, r) - betainc(k + 1, m, l))
            grad += (k + m) * (aa[i] * mass + bb[i] * moment)
        return -grad @ x, -grad

    fit = minimize(
        obj,
        start.x if warm is None else list(map(float, map(Q, warm["x"]))),
        jac=True,
        bounds=limits,
        constraints=[{"type": "ineq", "fun": lambda x: -A @ x, "jac": lambda x: -A}],
        method="SLSQP",
        options={"ftol": 1e-14, "maxiter": 2000},
    )
    # An integer feasible repair close to the numerical solution.
    from scipy.optimize import milp, Bounds, LinearConstraint

    unit = 10**8
    lo = np.maximum([a * unit for a, b in limits], np.floor(fit.x * unit) - 8)
    hi = np.minimum([b * unit for a, b in limits], np.ceil(fit.x * unit) + 8)
    repair = milp(
        np.zeros(len(limits)),
        integrality=np.ones(len(limits)),
        bounds=Bounds(lo, hi),
        constraints=LinearConstraint(A, -np.inf, 0),
    )
    if not repair.success:
        raise RuntimeError(repair.message)
    x = [Q(round(a), unit) for a in repair.x]
    _, gradient = evaluate(k, m, x, lines)
    plane = linprog(
        -np.array(gradient, dtype=float),
        A_ub=A,
        b_ub=np.zeros(len(rows)),
        bounds=limits,
        method="highs",
    )
    if not plane.success:
        raise RuntimeError(plane.message)
    dual = [Q(max(0, round(-a * unit)), unit) for a in plane.ineqlin.marginals]
    return {"k": k, "m": m, "x": list(map(str, x)), "dual": list(map(str, dual))}


def display(value, upward=False):
    scale = 10**10
    units, remainder = divmod(value.numerator * scale, value.denominator)
    units += upward and remainder != 0
    return f"{units // scale}.{units % scale:010d}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path)
    p.add_argument("--discover", type=int, nargs=2, metavar=("K", "N"))
    args = p.parse_args()
    if args.discover:
        k, n = args.discover
        previous = json.loads(args.file.read_text()) if args.file.exists() else []
        warm = next((e for e in previous if (e["k"], e["m"]) == (k, n - k)), None)
        entry = discover(k, n - k, warm)
        if warm:
            old_lo, old_hi = bounds(warm)
            lo, hi = bounds(entry)
            if not (lo >= old_lo and hi <= old_hi):
                if hi - lo >= old_hi - old_lo:
                    entry = warm
        data = [e for e in previous if (e["k"], e["m"]) != (k, n - k)] + [entry]
        args.file.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    results = []
    for entry in json.loads(args.file.read_text()):
        lo, hi = bounds(entry)
        k, m = entry["k"], entry["m"]
        results.append((k, m, lo, hi))
        print(f"k={k}, n={k + m}: {display(lo)} to {display(hi, upward=True)}")
    for k, m, lo, hi in results:
        for j, b, ll, hh in results:
            if j == k and b == m + 1 and lo > hh:
                print(
                    f"Exact strict decrease at k={k}, n={k + m}: gap >={display(lo - hh)}."
                )
            if j == k and b == m + 1 and ll > hi:
                print(f"Exact strict increase at k={k}, n={k + m}.")


if __name__ == "__main__":
    main()
