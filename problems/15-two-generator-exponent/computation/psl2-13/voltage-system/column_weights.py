"""Indexed columns for the column-torus weight component of the voltage system.

Write x_i for a coordinate of the 11-by-11 matrix X. The order-13 law for
the lift of its matrix unit is exactly the vanishing of the sum of f_i over
that coordinate line. Thus f_i has no x_i^12 term and is uniquely Delta_i P_i
with P_i=0 at x_i=0. The degree of P_i is at most 13 and each exponent at
most 12. This follows by integrating powers in x_i of degree 0..11 (the
successive leading factors 1..12 in the difference map are invertible).

Let t scale column c by t_c. In the rescaled model the chosen lift of unit i
comes from the t_c-th power of its original lift, acting at Xt. Its voltage is
the sum of f_i(Xt+n e_i) for 0<=n<t_c, hence Delta_i[P_i(Xt)]. The other two
unknowns transform by k_s(X) -> k_s(Xt). Unit order 13 makes these transports
a linear action of the torus. The homogeneous bad-lift and kernel-norm
conditions are stable because the rescaled unit powers generate the same
transformation group, after changing the domain coordinates.

A separating power statistic has the form det(A)Q(A), with Q quadratic.
At the identity matrix, as t varies this statistic is the sum of characters
of weights mu=ones+2e_c or ones+e_c+e_d. Since its value at identity is
nonzero, at least one character projection retains a nonzero target. The
torus has invertible order in F13. The power of the chosen lift evaluated
at zero depends linearly on the voltages, so projection can be applied to
the voltages themselves. There are two shapes of equal-size catalogues under
relabeling. To keep the target at I in the fixed monomial row basis, test
all 66 specified weights. Relabeling columns moves I to a permutation matrix;
two canonical shapes may alternatively be used with the relocated targets.

In such a character space each of P_i, k_upper, k_lower is an ordinary
homogeneous column-multidegree-mu polynomial. Indeed column degrees have
the given residues modulo 12 and already sum to 13 at their minima. The
monomials of P_i must contain x_i. A vertical change z -> z+G(X) of the
same multidegree changes P_i by G-G|_(x_i=0) and k_s by G(sX)-sG(X).
For each monomial choose G's coefficient to zero the P_i coefficient at
its first occupied coordinate. This removes one free choice per monomial
and output coordinate, preserves split laws, and fixes X=0. All these gauge choices may be imposed at once, monomial by monomial.
The default catalogue uses this gauge; --ungauged retains all choices.

If A=prod_c binom(10+mu_c,mu_c), per output coordinate there are A choices
of monomial for each complement generator and A*mu_c/(10+mu_c) for a
translation unit in column c. Subtract A for the optional gauge. These
are exact counts of independent unknown coefficients prior to imposing
the remaining equations. For the ordered lift of I, the thirteenth power
sums its degree-12 voltage along the I-line, yielding minus its top degree
evaluated at I. The top part is the sum of partial derivatives of the P_i
over diagonal units, since the fixed suffix translations preserve degree
12. Only m=prod_c X_cc^mu_c contributes: its coefficients occur with scalar
-mu_c. Thus ten entries remain in the gauge-fixed target row. A JSON request
of type target_support returns all their explicit column indices. No rank
or consistency claim follows from the counts.

Use --catalog for counts, --test for exact checks, and otherwise pass JSON
lines. An 'unknown' query decodes a column index. Other requests match the
main oracle's named/indexed rows, with 'column' giving a projected column
index. The output is the F13 matrix entry and right-hand side. This script
uses ordinary unit lifts, with no extra identity generator.
"""

import argparse
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, prod
from random import Random
import json
import sys
from oracle import System, U, L, N, P, UPPER, LOWER, act, coefficient
from catalog import Catalog, known_module


@cache
def monomials(degree):
    return tuple(combinations_with_replacement(range(11), degree))


class Columns:
    def __init__(self, mu, d=1, gauge=True):
        mu = tuple(mu)
        if len(mu) != 11 or min(mu) < 1 or sum(mu) != 13:
            raise ValueError("weight must be ones plus two column degrees")
        self.mu, self.d, self.gauge = mu, d, gauge
        self.A = prod(comb(10 + t, t) for t in mu)
        self.blocks = {}
        self.starts = {}
        self.size = 0
        for g in (*range(1, N + 1), U, L):
            choices = [monomials(t) for t in mu]
            if g <= N:
                c, r = divmod(g - 1, 11)
                choices[c] = tuple(
                    m
                    for m in choices[c]
                    if r in m and not (gauge and c == 0 and min(m) == r)
                )
            count = d * prod(map(len, choices))
            self.blocks[g] = choices
            self.starts[g] = self.size
            self.size += count
        expected = self.A * (2 + 11 * sum(Fraction(t, t + 10) for t in mu) - int(gauge))
        assert self.size == d * expected

    def unknown(self, index):
        if not 0 <= index < self.size:
            raise IndexError("projected column outside catalogue")
        g = next(g for g in reversed(self.blocks) if self.starts[g] <= index)
        n, coord = divmod(index - self.starts[g], self.d)
        powers = []
        for c, opts in enumerate(self.blocks[g]):
            n, j = divmod(n, len(opts))
            m = opts[j]
            for r in sorted(set(m)):
                powers.append([11 * c + r, m.count(r)])
        assert n == 0
        return {
            "generator": g,
            "component": coord,
            "primitive": g <= N,
            "powers": powers,
        }

    def index(self, g, coord, powers):
        if not 0 <= coord < self.d:
            raise IndexError("invalid output coordinate")
        power = dict(powers)
        if len(power) != len(powers) or any(
            not 0 <= i < N or not isinstance(a, int) or not 1 <= a <= 12
            for i, a in power.items()
        ):
            raise ValueError("invalid monomial")
        n = 0
        for c, opts in reversed(list(enumerate(self.blocks[g]))):
            m = tuple(r for r in range(11) for _ in range(power.get(11 * c + r, 0)))
            n = n * len(opts) + opts.index(m)
        return self.starts[g] + n * self.d + coord


def entry(row, u):
    if not u["primitive"]:
        return coefficient(row, u, u["component"] + 1)
    i = u["generator"] - 1
    j = u["component"]
    powers = dict(u["powers"])
    a = powers.pop(i)
    result = 0
    for (g, x), w in row.items():
        if g != u["generator"]:
            continue
        v = w[j] * (pow((x[i] + 1) % P, a, P) - pow(x[i], a, P))
        for l, b in powers.items():
            v = v * pow(x[l], b, P) % P
        result += v
    return result % P


def target_support(W, coord):
    powers = [[11 * c + c, a] for c, a in enumerate(W.mu)]
    return [
        [W.index(11 * c + c + 1, coord, powers), (-a) % P]
        for c, a in enumerate(W.mu)
        if c or not W.gauge
    ]


def mon(x, powers):
    return prod(pow(x[j], n, P) for j, n in powers) % P


def test():
    rng = Random(204915)
    scalar = System()
    for mu in ([3] + [1] * 10, [2, 2] + [1] * 9):
        W = Columns(mu)
        full = Columns(mu, gauge=False)
        for _ in range(100):
            i = rng.randrange(W.size)
            u = W.unknown(i)
            assert W.index(u["generator"], u["component"], u["powers"]) == i
            t = [rng.randrange(1, 13) for _ in mu]
            x = [rng.randrange(1, 13) for _ in range(N)]
            xt = [a * t[j // 11] % 13 for j, a in enumerate(x)]
            chi = prod(pow(a, p, 13) for a, p in zip(t, mu)) % 13
            if u["primitive"]:
                j = u["generator"] - 1

                def delta(v):
                    xp = list(v)
                    xp[j] = (xp[j] + 1) % P
                    return (mon(xp, u["powers"]) - mon(v, u["powers"])) % P

                z = 0
                for _ in range(t[j // 11]):
                    z += delta(xt)
                    xt[j] = (xt[j] + 1) % 13
                assert z % 13 == chi * delta(x) % 13
            else:
                assert mon(xt, u["powers"]) == chi * mon(x, u["powers"]) % 13
        # Check an actually nonzero projected coefficient against the binomial
        # expansion of Delta_i m and the original unrestricted coefficient reader.
        p = [[11 * c, a] for c, a in enumerate(mu)]
        i = W.index(111, 0, p)
        u = W.unknown(i)
        row, _ = scalar.equation(
            {
                "type": "word",
                "word": [-1, -111, 1, 111],
                "X": [[k, 1] for k in range(N)],
            }
        )
        z = entry(row, u)
        assert z != 0 and z == coefficient(
            row, {"generator": 111, "component": 0, "powers": p[:-1]}, 1
        )
        target, _ = scalar.equation({"type": "target"})
        support = dict(target_support(W, 0))
        for i, v in support.items():
            assert entry(target, W.unknown(i)) == v
        for j in range(30):
            i = rng.randrange(W.size)
            assert entry(target, W.unknown(i)) == support.get(i, 0)
        # A pure gauge must evaluate to zero on a closed word, including a
        # split-group relation with a nontrivial PSL2 action on the monomial.
        for req in (
            {"type": "presentation", "index": 0},
            {"type": "bad", "q": {"v": [[0, 1]], "s": "u"}},
            {"type": "unit", "i": 0},
        ):
            row, _ = scalar.equation(dict(req, X=[[k, 1 + (k % 7)] for k in range(N)]))
            v = 0
            for (g, x), weights in row.items():
                if g in (U, L):
                    y = act(UPPER if g == U else LOWER, x)
                else:
                    y = scalar.move(g, x)
                v += weights[0] * (mon(y, p) - mon(x, p))
            assert v % 13 == 0
        print(
            "weight",
            mu,
            "monomials",
            W.A,
            "ungauged",
            full.size,
            "gauge-fixed",
            W.size,
            "checked nonzero entry",
            z,
        )
    print(
        "200 random torus-action and index checks; six pure-gauge word checks passed."
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument(
        "--weight",
        default="same",
        help="same, split, or eleven comma-separated positive degrees summing to 13",
    )
    ap.add_argument("--known-module", default="simple_0")
    ap.add_argument("--ungauged", action="store_true")
    ap.add_argument("--catalog", action="store_true")
    ap.add_argument("--test", action="store_true")
    args = ap.parse_args()
    if args.test:
        test()
        return
    mu = {"same": [3] + [1] * 10, "split": [2, 2] + [1] * 9}.get(args.weight)
    if mu is None:
        mu = list(map(int, args.weight.split(",")))
    D = System(known_module(args.known_module))
    cat = Catalog(D)
    W = Columns(mu, D.d, not args.ungauged)
    if args.catalog:
        print(
            json.dumps(
                {
                    "module": args.known_module,
                    "dimension": D.d,
                    "weight": mu,
                    "gauge_fixed": W.gauge,
                    "column_monomials": W.A,
                    "unknowns": W.size,
                }
            )
        )
        return
    for line in sys.stdin:
        r = json.loads(line)
        if r["type"] == "target_support":
            print(
                json.dumps(
                    {"entries": target_support(W, r.get("component", 0)), "rhs": 1}
                )
            )
            continue
        if r["type"] == "unknown":
            print(json.dumps(W.unknown(r["index"])))
            continue
        u = W.unknown(r["column"])
        if r["type"] == "indexed":
            r = cat.request(r["family"], r["index"])
        if r["type"] == "skip":
            ans = {"entry": 0, "rhs": 0}
        else:
            row, rhs = D.equation(r)
            ans = {"entry": entry(row, u), "rhs": rhs}
        print(json.dumps(ans))


if __name__ == "__main__":
    main()
