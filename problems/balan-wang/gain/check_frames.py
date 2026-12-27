"""Check complementary-block identities and bound a Parseval score.

Each input file supplies only integer row directions. First normalize
the individual rows and then whiten columns. All comparisons are integral.
"""

import argparse
import json
import sys
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "crowding"))
from profile_frames import bits, masks, squared_minors
from verify_profile import eliminate, exact_div, grams, require


def table(gram, t, norm, rank):
    """t times the principal minors at ranks rank-1 and rank by bordered elimination."""
    n = len(norm)
    ans = {}
    top = 0
    for H in combinations(range(n), rank - 1):
        key = sum(1 << i for i in H)
        rest = [i for i in range(n) if not key & (1 << i)]
        order = list(H) + rest
        lead, res = eliminate([[gram[i][j] for j in order] for i in order], rank - 1, t)
        require(lead is not None, "dependent rows")
        den = prod(norm[i] for i in H)
        ans[key] = exact_div(lead, den)
        for a, i in enumerate(rest):
            value = exact_div(res[a][a], den * norm[i])
            full = key | (1 << i)
            require(value > 0 and value == ans.get(full, value), "bordered minor")
            ans[full] = value
            top += 1
    require(top == rank * comb(n, rank), "reconstructed incidences")
    return ans


def score(rows, digits=12):
    require(type(digits) is int and digits > 0, "precision")
    p = squared_minors(rows)
    n = len(rows)
    m = (n + 1) // 2
    _, _, g, t, d = grams(rows)
    q = [[(d[i] * t if i == j else 0) - g[i][j] for j in range(n)] for i in range(n)]
    a = table(g, t, d, m)
    b = table(q, t, d, m - 1)
    require(p[0] == t, "volume scale")
    full = (1 << n) - 1
    require(all(p[s] == u for s, u in a.items()), "Gram versus Laplace expansion")
    require(all(b[full ^ s] == p[s] for s in masks(n, m)), "complementation")

    num = den = 1
    choice = None
    triples = 0
    for S in masks(n, m):
        T = full ^ S
        # Suppress common factors m and m-1 in the two squared evaluation laws.
        # A fraction is kept as a pair of positive integers.
        r = {i: (p[S], p[S ^ i]) for i in bits(S)}
        for j in bits(T):
            gamma = {i: (a[S ^ i ^ j], a[S ^ i]) for i in r}
            star = {i: (b[T ^ j ^ i], b[T ^ j]) for i in r}
            for i in r:
                u, v = gamma[i][0], p[S]
                if choice is None or u * den > v * num:
                    num, den = u, v
                    choice = (
                        [l.bit_length() - 1 for l in r],
                        i.bit_length() - 1,
                        j.bit_length() - 1,
                    )
            for i, k in combinations(r, 2):
                # r_i gamma_lk gamma'_il = r_k gamma_li gamma'_kl after squaring.
                left = (r[i], gamma[k], star[i])
                right = (r[k], gamma[i], star[k])
                require(
                    prod(x[0] for x in left) * prod(x[1] for x in right)
                    == prod(x[0] for x in right) * prod(x[1] for x in left),
                    "distance cancellation",
                )
                triples += 1
    require(num >= den and triples == comb(n, m) * comb(m, 2) * (n - m), "coverage")
    grid = 10**digits

    def root(u, v):
        w = isqrt(grid**2 * u // v)
        require(w * w * v <= grid**2 * u < (w + 1) ** 2 * v, "root check")
        return w

    k = root(num, den)
    return {
        "dimension": m,
        "blocks": comb(n, m),
        "triples": triples,
        "den": grid,
        "kappa": [k, k + 1],
        "exchange": choice,
        "parseval_score": [
            root(den, den + m * (n - m) * num),
            1 + root(den, den + num),
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, nargs="+")
    parser.add_argument("--digits", type=int, default=12)
    args = parser.parse_args()
    for path in args.inputs:
        data = json.loads(path.read_bytes())
        print(path, json.dumps(score(data["rows"], args.digits)), flush=True)
