"""Small-dimensional exact amplitude decoder with an optional trimmed fit.

Rows are integers. Observations are integers or explicit rational numbers.
With no trimming, first take a closest sum-error fit and then re-solve
on the largest measurements. With k positive, discard the k largest
residuals and return the trimmed minimizer itself. The finite search
uses binomial(2m-1,m) times 2^(m-1) signed interpolation candidates.

Coordinates are those of the input matrix A. To use the same calculation
in Parseval coordinates identify z with the signal (A^T A)^(1/2) z.
The squared signal norm then equals the squared length of A z.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, product
import json
import sys
from math import gcd, isqrt, lcm
from pathlib import Path

from check_equalize import assess, audit, check, normal, read, validate
from check_extrapolation import minors, exchange


def dot(r, z):
    return sum(a*b for a, b in zip(r, z, strict=True))


def values(A, z):
    return [dot(r, z) for r in A]


def amplitudes(A, z):
    return list(map(abs, values(A, z)))


def signal_norm2(A, z):
    """Squared norm under the Parseval identification."""
    return sum(t*t for t in values(A, z))


def distance2(A, u, v):
    return min(signal_norm2(A, [a+s*b for a, b in zip(u, v, strict=True)]) for s in (-1, 1))


def data(y, n):
    check(len(y) == n and all(type(t) in (int, Q) for t in y), "exact readings")
    den = lcm(*(v.denominator for v in y))
    return [int(t*den) for t in y], den


def solve(A, B, t):
    """Interpolation by the inverse columns of the selected block."""
    m = len(B)
    out = [Q(0)]*m
    for i, value in zip(B, t, strict=True):
        if not value:
            continue
        z = normal([A[j] for j in B if i != j])
        a = Q(value, dot(A[i], z))
        out = [x+a*v for x, v in zip(out, z, strict=True)]
    check([dot(A[i], out) for i in B] == list(t), "linear solve")
    return out


class Decoder:
    """Precompute the signed extrapolation matrices for repeated observations."""

    def __init__(self, rows):
        n, m = validate(rows)
        check(n == 2*m-1, "threshold row count")
        self.A = [r[:] for r in rows]
        self.n, self.m = n, m
        p = minors(self.A)
        self.blocks = []
        for B, det in p.items():
            C = tuple(j for j in range(n) if j not in B)
            Z = [[(-1)**sum(min(i, j) < k < max(i, j) for k in B)
                  * p[exchange(B, i, j)] for i in B] for j in C]
            self.blocks.append((B, C, det, Z))

    def fit(self, y, trim=0):
        """Return a global least absolute deviation fit after ignoring trim residuals."""
        n, m = self.n, self.m
        check(type(trim) is int and 0 <= trim <= n-m, "trim")
        y, den = data(y, n)
        best = None
        for B, C, det, Z in self.blocks:
            clipped = [max(y[i], 0) for i in B]
            fixed = [max(-y[i], 0)*abs(det) for i in B]
            for signs in product((1, -1), repeat=m-1):
                t = [x*s for x, s in zip(clipped, (1, *signs), strict=True)]
                errors = fixed + [abs(abs(dot(r, t))-abs(det)*y[j])
                                  for j, r in zip(C, Z, strict=True)]
                loss = sum(sorted(errors)[:n-trim]) if trim else sum(errors)
                if best is None or loss*divisor < best*abs(det):
                    best, divisor = loss, abs(det)
                    which, rhs = B, t
                    if not best:
                        break
            if not best:
                break
        z = solve(self.A, which, [Q(t, den) for t in rhs])
        observed = sorted(abs(den*u-v) for u, v in zip(amplitudes(self.A, z), y, strict=True))
        check(sum(observed[:n-trim])*divisor == best, "objective readback")
        return z, Q(best, divisor*den)

    def decode(self, y):
        """The second, large-reading step is essential to the sharp guarantee."""
        z, _ = self.fit(y)
        B = sorted(range(self.n), key=lambda i: -y[i])[:self.m]
        t = [-y[i] if dot(self.A[i], z) < 0 else y[i] for i in B]
        return solve(self.A, B, t)


def margin(A, z):
    """Compute the signal-dependent threshold before sign patterns can disagree.

    This uses the dual norm of the sum of absolute errors, namely the maximum.
    The linear dependence for each m+1 rows is obtained by determinant expansion.
    """
    n, m = validate(A)
    check(len(z) == m and all(type(x) in (int, Q) for x in z), "exact signal")
    readings = values(A, z)
    p = minors(A)
    out = None
    for J in combinations(range(n), m+1):
        c = [(-1)**k*p[J[:k]+J[k+1:]] for k in range(m+1)]
        v = [readings[i]*a for i, a in zip(J, c, strict=True)]
        check(not sum(v), "circuit relation")
        # The flipped subset can be taken inside the final m indices.
        scale = max(map(abs, c))
        t = min(Q(2*abs(sum(S)), scale) for h in range(1, m+1)
                for S in combinations(v[1:], h))
        out = t if out is None else min(out, t)
    return out


def gain_squared(A, retained, *, parseval=True):
    """Worst signed lower sum score squared over all retained-row subsets.

    For parseval=True the signal metric is ||A z||. Set it false to use
    the unmodified input coordinates and Euclidean signal norm.
    """
    n, m = validate(A)
    check(type(retained) is int and m <= retained <= n, "retained rows")
    answer = None
    for J in combinations(range(n), m-1):
        z = normal([A[i] for i in J])
        a = amplitudes(A, z)
        check(tuple(i for i, v in enumerate(a) if not v) == J, "not full spark")
        den = dot(a, a) if parseval else dot(z, z)
        val = Q(sum(sorted(a)[:retained])**2, den)
        answer = val if answer is None else min(val, answer)
    return answer


def certificate(A, y, trim, z, budget, *, parseval=True):
    """A posteriori guarantee, valid if the unknown true signal meets the budget.

    This accepts any proposed z. It does not require global optimality.
    A null result means that this sufficient test failed.
    """
    n, m = validate(A)
    check(n == 2*m-1 and type(trim) is int and 0 <= trim <= n-m, "trim or count")
    check(type(budget) in (int, Q) and budget >= 0, "budget")
    data(y, n)
    gap = margin(A, z)
    t = sum(sorted(abs(u-v) for u, v in zip(y, amplitudes(A, z), strict=True))[:n-trim])
    if gap <= t+budget or n-2*trim < m+1:
        return None
    gamma = gain_squared(A, n-2*trim, parseval=parseval)
    return dict(margin=str(gap), loss=str(t), gamma_squared=str(gamma),
                error_squared_at_most=str((t+budget)**2/gamma))


def integer_design(record, precision=30):
    """Make the multipliers integral, then recheck both bounds on this exact design."""
    audit(record)
    check(type(precision) is int and 1 <= precision <= 100, "precision")
    w = record["weights"]
    mult = [isqrt(t*10**(2*precision)//max(w)) for t in w]
    check(min(mult) > 0, "increase precision")
    g = gcd(*mult)
    mult = [v//g for v in mult]
    audit(dict(record, weights=[t*t for t in mult]))
    return [[v*t for v in row] for row, t in zip(record["rows"], mult, strict=True)]


def example(A):
    """Exact sharp midpoint, generic outliers and one additional background error."""
    decoder = Decoder(A)
    n, m = decoder.n, decoder.m
    tau2, _, witnesses, _ = assess(A, [1]*n)
    choices = []
    for J, i in witnesses:
        z = normal([A[j] for j in J])
        choices.append((Q(dot(A[i], z)**2, signal_norm2(A, z)), J, i, z))
    active, J, i, z = min(choices)
    check(active == tau2, "active inverse column")
    # S=1, R <= 1, tau <= 1 in the Parseval normalization.
    eps = tau2/(2*(1+2*m))
    h = [eps*t/dot(A[i], z) for t in z]
    v = normal([A[j] for j in range(n) if j not in J and j != i])
    v = [3*x for x in v]
    signals = [[a+s*b for a, b in zip(v, h, strict=True)] for s in (-1, 1)]
    check(all(signal_norm2(A, x) >= 1 for x in signals), "size")
    pair = [amplitudes(A, x) for x in signals]
    y = [(a+b)/2 for a, b in zip(*pair, strict=True)]
    for u in pair:
        check([abs(a-b) for a, b in zip(y, u, strict=True)] ==
              [eps*int(j == i) for j in range(n)], "one changed label")
    answer = decoder.decode(y)
    risk = eps**2/tau2
    check(all(distance2(A, answer, x) == risk for x in signals), "midpoint risk")
    # A deterministic signal outside a finite union of hyperplanes.
    k = (m-2)//2
    t = 1
    while True:
        u = [t**j for j in range(m)]
        gap = margin(A, u)
        if gap:
            break
        t += 1
    y = amplitudes(A, u)
    for j in range(k):
        y[j] = -1-sum(y)
    fitted, cost = decoder.fit(y, trim=k)
    check(not cost and not distance2(A, u, fitted), "generic outlier recovery")
    cert = certificate(A, y, k, fitted, 0)
    check(cert is not None and Q(cert["error_squared_at_most"]) == 0, "exact certificate")
    # Add background error small relative to the true signature gap.
    # In Parseval coordinates g is at most sqrt(n)-Lipschitz in signal norm.
    background = gap*tau2/(8*n)
    y[-1] += background
    fitted, cost = decoder.fit(y, trim=k)
    cert = certificate(A, y, k, fitted, background)
    check(cert is not None and cost <= background and
          distance2(A, u, fitted) <= Q(cert["error_squared_at_most"]), "mixed error")
    return dict(rows=n, dimension=m, worst_label=i, zero_labels=list(J),
                tau_squared=str(tau2), epsilon=str(eps), both_squared_errors=str(risk),
                generic_signal=u, outlier_count=k, true_margin=str(gap), mixed=cert)


def arguments(argv):
    # argparse on older Python versions treats e.g. "-1/3" as a switch.
    # Only quote tokens that are legitimate strictly signed numeric data.
    # Fraction accepts surrounding whitespace on every supported version.
    out = []
    for arg in argv:
        if arg.startswith("-") and not arg.startswith("--"):
            try:
                Q(arg)
            except (ZeroDivisionError, ValueError):
                pass
            else:
                arg = " "+arg
        out.append(arg)
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--integer-design", action="store_true",
                        help="use certified integral multipliers from a weight record")
    parser.add_argument("--readings", nargs="+", type=Q)
    parser.add_argument("--trim", type=int, default=0)
    parser.add_argument("--budget", type=Q,
                        help="test an outlier certificate with this extra sum budget")
    parser.add_argument("--raw-metric", action="store_true",
                        help="with --budget use Euclidean input coordinates, default Parseval")
    args = parser.parse_args(arguments(sys.argv[1:]))
    check(not args.raw_metric or args.budget is not None, "use --budget with --raw-metric")
    obj = read(args.input)
    rows = integer_design(obj) if args.integer_design else obj["rows"]
    if args.readings is None:
        check(not args.trim and args.budget is None, "give readings for trim or budget")
        out = example(rows)
    else:
        decoder = Decoder(rows)
        if args.trim:
            z, loss = decoder.fit(args.readings, args.trim)
            out = dict(trimmed_loss=str(loss))
        else:
            z = decoder.decode(args.readings)
            out = {}
        out.update(coordinates=list(map(str, z)))
        if args.budget is not None:
            out["metric"] = "input" if args.raw_metric else "Parseval"
            out["certificate"] = certificate(rows, args.readings, args.trim, z,
                                             args.budget, parseval=not args.raw_metric)
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
