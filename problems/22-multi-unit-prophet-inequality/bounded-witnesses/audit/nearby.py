"""Stress the caps of the 41 smaller trials using exact ticket counts.

These tests refer to this construction, not to the minimum over all trials.
Run from the repository with Python 3.10 or newer.
"""

from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT.parent / "adjacent-optimizers/anc/input.txt"
MODULE = run_path(str(ROOT / "anc/witness.py"))
S, Q = MODULE["S"], MODULE["Q"]
require = MODULE["check"]


def cases():
    values = iter(tuple(map(int, row.split())) for row in SOURCE.read_text("ascii").splitlines())
    for k, n, unit, c in values:
        require(S == unit and c > 0, "header")
        yield k, n, c, [next(values) for _ in range(k * (n - k))]


def at_height(rows, c, base, cap):
    slack = cap * base - rows[0][3] * S
    require(slack > 0, "positive room")
    count = (S * S * c + slack - 1) // slack
    require(1 < count < S, "ticket range")
    # The strict upper endpoint fails on removing the last raised ticket.
    require(S * S * c > (count - 1) * slack, "one less ticket passed")
    require(S * S * c < count * slack, "strict cap did not hold")
    return count


def altered(k, n, data, c, base, cap):
    count = at_height(data, c, base, cap)
    items = []
    end, s = 0, 0
    for _, _, right, d in data + [(0, 0, S, 0)]:
        for y in sorted({right, min(count, right)}):
            if y <= end:
                continue
            x = d * count + (c * S if y <= count else 0)
            s += (y - end) * x
            items.append((y, x, s))
            end = y
    require(end == S and s == count * base, "preserved mean")
    require(max(v for _, v, _ in items) * S < cap * s, "altered cap")
    require(len(items) <= k * (n - k) + 2, "support")
    return MODULE["evaluate"](k, n, items)


def square_test(k, n, numerator):
    # Compare a positive difference with the claimed lower estimate.
    require(numerator > 0, "sign before squaring")
    return (400 * (n - 1) * numerator) ** 2 * n * (n - k) - k * Q ** 2


def reports():
    # Rerun the published verifiers to regenerate these inputs.
    folder = ROOT / "verified"
    other = ROOT.parent / "adjacent-optimizers/verified"
    rows = [x.split() for x in (folder / "smaller.txt").read_text().splitlines()]
    w = [x.split() for x in (folder / "witness.txt").read_text().splitlines()]
    require([x for x in rows if x[0] in ("Witness", "Critical")] == w, "ordinary trial rows")
    sharp = [x for x in w if x[0] == "Critical"]
    require(len(sharp) == 41, "number of critical caps")
    w = [x for x in w if x[0] == "Witness"]
    bounds = {}
    for k, n, left, right in rows[:44]:
        require(int(right) == int(left) + 1, (k, n))
        bounds[int(k), int(n)] = int(left)
    for name in ("proof", "forward"):
        raw = (other / (name + ".txt")).read_text().splitlines()[:44]
        prior = {(int(k), int(n)): int(l) for k, n, l, *_ in map(str.split, raw)}
        require(prior == bounds and len(prior) == 44, "lower numerators")
        if name == "proof":
            for k, n, left, right, *_ in map(str.split, raw):
                require(int(right) == int(left) + 1, (k, n, "prior upper endpoint"))
    scores = {(int(k), int(n)): (int(cap), int(count), int(score))
              for label, k, n, cap, count, score in w}
    require(len(w) == len(scores) == 41, "number of trials")
    require(all(label == 'Witness' for label, *_ in w), 'label')
    caps = {(int(k), int(n)): tuple(map(int, (cap, count, score)))
            for _, k, n, cap, count, score in sharp}
    require(caps.keys() == scores.keys(), "sharp pairs")
    return bounds, scores, caps


def first_piece(bounds, caps):
    # At q = z/S, every visit with a free slot contributes q.
    # A backward recursion gives S^(j+b) times the expected live time.
    path = ROOT / "anc/caps.txt"
    data = iter(tuple(map(int, row.split())) for row in path.read_text("ascii").splitlines())
    pending = set(caps)
    T = 10**20
    for k, n, j0, fee, z, credit in data:
        pending.remove((k, n))
        require(j0 == caps[k, n][0] and fee > 0 and 0 < z < S, "start")
        m = n - k
        rows = [next(data) for _ in range(k * m)]
        rates = {i: a for i, a, _, _ in rows}
        require(all(z < a < S for a in rates.values()), "first piece")
        live = [0] * (m + 1)
        for j in range(1, k + 1):
            live[0] = j * S**j
            for b in range(1, m + 1):
                a = rates[(j - 1) * m + b - 1]
                live[b] = S**(j + b) + a * live[b] + (S - a) * live[b - 1]
        # Direct evaluation at z/S, in units of 1/(Q*T*S^(n+2)).
        score = bounds[k, n - 1] + 1
        capped = MODULE["bernstein"](k, n, z)[0]
        slack = Q * (T * S * z * live[m] + fee * (T * S - j0 * z) * S**n)
        slack -= score * T * S**2 * capped
        modified = slack - Q * fee * z * S**n
        require(modified < 0 < slack, "changing J must reverse the sign")
        if (k, n) == (2, 42):
            print("First piece at 42, floors in units of 10^-40",
                  slack // (T * S**(n + 2)), modified // (T * S**(n + 2)))
            _, _, items = MODULE["construct"](k, n, credit, rows, 178)
            v, p = MODULE["evaluate"](k, n, items)
            require(Q * v < bounds[k, n - 1] * p, "alternative 178 trial")
            print("New record with ticket count recomputed at 178", Q * v // p)
    require(not pending, "critical cases")
    print("Increasing J by one reverses actual coverage at the first knot in all 41 cases")


def main():
    bounds, scores, caps = reports()
    first_piece(bounds, caps)
    trials = {(k, n): (c, data) for k, n, c, data in cases()}
    require(trials.keys() == bounds.keys(), "input records")
    weak = []
    for (k, n), (cap, h, score) in sorted(scores.items()):
        c, data = trials[k, n]
        numerator, _, ratio = caps[k, n]
        require(numerator + 1 < cap * 10**20, "improvement in the cap")
        require(bounds[k, n] <= ratio < bounds[k, n - 1] - 1, "new witness")
        base, prev = S * c, 0
        for _, _, end, value in data:
            base += (end - prev) * value
            prev = end
        target, count, terms = MODULE["construct"](k, n, c, data)
        require(target == cap and count == h == at_height(data, c, base, cap), "trial")
        u, l = bounds[k, n - 1], bounds[k, n]
        least, most = u - l - 1, u - l + 1
        require(least > 0 and square_test(k, n, least) > 0, "lower estimate")
        require(((n - 1) * most) ** 2 * n * (n - k) <= 4 * k * Q ** 2, "upper estimate")
        require(u > score + 1, "strict comparison")
        # Bound the margin of the actual trial relative to the shorter infimum.
        # Both the stored law ratio and the infimum have one-unit brackets.
        if square_test(k, n, u - score - 1) <= 0:
            require(square_test(k, n, u + 1 - score) < 0, "ambiguous margin")
            weak.append((k, n))
            v, p = altered(k, n, data, c, base, cap + 1)
            margin = u - Q * v // p - 1
            print(k, n, "raised cap", cap + 1, "gap lower numerator", margin)
            require(margin > 0 and square_test(k, n, margin) > 0, "raised cap insufficient")
        if (k, n) == (2, 42):
            require(len({x for _, x, _ in terms}) == 82, "values")
            v, p = altered(k, n, data, c, base, 178)
            require(Q * v > (u + 1) * p, "modified trial did not fail")
            print("Distinct values at height 179", len(terms))
            print("Height 178 ratio floor in units of 10^-40", Q * v // p)
            print("Preceding upper numerator", u + 1)
    require(weak == [(2, n) for n in (20, 23, 30, 32, 33, 35, 42)], "small gaps")
    print("All 41 critical intervals lie below the earlier trial caps")
    print("Removing one raised ticket violates all 41 original caps")
    print("Both endpoints match the 44 proof intervals and all 44 forward lower numerators match")
    print("Both quantitative estimates verified on all 41 optimal differences")
    print("Trial margins exceed the lower estimate in 34 cases and fall short in seven")
    print("Increasing those seven caps by one suffices for the lower estimate")


if __name__ == "__main__":
    main()
