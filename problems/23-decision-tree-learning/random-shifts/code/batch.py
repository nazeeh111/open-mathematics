"""An anchor-independent batch of Walsh queries and exact integer rounding."""
from fractions import Fraction as F
from math import comb
from random import Random
from statistics import median
import json
from paths import require, mobius, subsets


def transform(values):
    """Normalized Walsh transform of values in ordinary binary order."""
    q = list(values)
    i = 1
    while i < len(q):
        for j in range(0, len(q), 2*i):
            for k in range(j, j+i):
                q[k], q[k+i] = q[k]+q[k+i], q[k]-q[k+i]
        i *= 2
    return [F(a, len(q)) for a in q]


def sign(t, x):
    return 1-2*((t & x).bit_count() % 2)


def image(t, rows):
    return sum(((t & row).bit_count() & 1) << i for i, row in enumerate(rows))


def query_points(rows, mask):
    out = [mask]
    for row in rows:
        out.extend([x ^ row for x in out])
    return out


def table(answers, rows, mask):
    return transform([answers[x] for x in query_points(rows, mask)])


def codebook(n, bins, rng):
    colors = [rng.randrange(bins) for _ in range(n)]
    width = n.bit_length()
    code = [[0]*width for _ in range(bins)]
    for j, c in enumerate(colors):
        for b in range(width):
            if ((j+1) >> b) & 1:
                code[c][b] |= 1 << j
    return colors, code


def propose(rows, colors, masks, answers, max_deg):
    base = table(answers, rows, 0)
    labels = [[table(answers, rows, mask) for mask in col] for col in masks]
    for z, b in enumerate(base):
        if not b:
            continue
        t = 0
        for idx, values in enumerate(labels):
            j = sum(int(col[z]*b < 0) << h for h, col in enumerate(values))
            if j:
                if j > len(colors) or colors[j-1] != idx:
                    break
                t |= 1 << (j-1)
        else:
            if t.bit_count() <= max_deg and image(t, rows) == z:
                yield t


def recover(n, oracle, plans, audits, degree, tau):
    points = set()
    for rows, _, masks in plans:
        points.update(query_points(rows, 0))
        for col in masks:
            for m in col:
                points.update(query_points(rows, m))
    for rows in audits:
        points.update(query_points(rows, 0))
    # The only access to labels. All points were chosen in advance.
    ans = {x: oracle(x) for x in sorted(points)}
    cand = set()
    for rows, colors, masks in plans:
        cand.update(propose(rows, colors, masks, ans, degree))
    data = [(rows, table(ans, rows, 0)) for rows in audits]
    coeff = {s: median([v[image(s, r)] for r, v in data]) for s in cand}
    return {s: w for s, w in coeff.items() if abs(w) >= 2*tau}, len(ans)


def convert(poly, a, d):
    ans = {}
    for t, wt in poly.items():
        for s in subsets(t):
            if s.bit_count() < d:
                ans[s] = ans.get(s, 0) + sign(t, a)*wt*(-2)**s.bit_count()
    return {s: round(w) for s, w in ans.items() if round(w)}


def derivative_identity():
    # Check the squared derivative identity and a deliberately incomplete list.
    comparisons, good, faults = 0, 0, 0
    for code in range(256):
        vals = [(code >> j) & 1 for j in range(8)]
        wh = transform(vals)
        approx = {s: w for s, w in enumerate(wh) if abs(w) >= F(1, 4)}
        err = [w-approx.get(s, 0) for s, w in enumerate(wh)]
        for d in range(1, 5):
            moment = sum(x*x*sum(4**j*comb(t.bit_count(), j) for j in range(d))
                         for t, x in enumerate(err))
            actual = F(0)
            for a in range(8):
                true = mobius([vals[a ^ x] for x in range(8)])
                got = convert(approx, a, d)
                wrong = False
                for s, v in enumerate(true):
                    if s.bit_count() >= d:
                        continue
                    wt = (-2)**s.bit_count()*sum(sign(t, a)*w
                                               for t, w in approx.items() if s & ~t == 0)
                    actual += (v-wt)**2
                    require(got.get(s, 0) == round(wt))
                    comparisons += 1
                    wrong |= round(wt) != v
                good += not wrong
                faults += wrong
            require(actual == 8*moment)
    return dict(tested_coefficients=comparisons, exact_anchor_lists=good,
                anchors_with_rounding_loss=faults)


def alias_check():
    checks = ranks = 0
    for u in range(8):
        for v in range(8):
            rows = [u, v]
            deficient = len(set(query_points(rows, 0))) < 4
            ranks += deficient
            for code in range(256):
                vals = [(code >> x) & 1 for x in range(8)]
                wh = transform(vals)
                for mask in range(8):
                    got = table(vals, rows, mask)
                    expected = [0]*4
                    for t, w in enumerate(wh):
                        expected[image(t, rows)] += w*sign(t, mask)
                    require(got == expected)
                    checks += len(got)
    return dict(bucket_comparisons=checks, rank_deficient_maps=ranks)


def experiment():
    # Reduced bin counts on a large ambient cube. All observed offsets are genuine.
    rng = Random(20261220)
    n = 257
    bits = [0, 8, 22, 71, 96, 128, 183, 256]

    def value(x):
        a, b, c, h, i, j, k, l = [(x >> p) & 1 for p in bits]
        return (b ^ h if c else i) if a else (k if j else c ^ l)

    def matrix():
        return [rng.getrandbits(n) for _ in range(8)]

    plans = [(matrix(), *codebook(n, 12, rng)) for _ in range(9)]
    audits = [matrix() for _ in range(9)]
    recovered, size = recover(n, value, plans, audits, 4, F(1, 32))

    def expand(x):
        return sum(((x >> j) & 1) << i for j, i in enumerate(bits))
    true = {expand(s): w for s, w in enumerate(transform([value(expand(x))
            for x in range(256)])) if w}
    require(true == recovered)
    for a in range(256):
        truth = mobius([value(expand(a ^ x)) for x in range(256)])
        for d in range(1, 6):
            want = {expand(t): w for t, w in enumerate(truth) if t.bit_count() < d and w}
            require(convert(recovered, expand(a), d) == want)
    return dict(variables=n, bins=12, batches=1, distinct_queries=size,
                walsh_terms=len(true), anchors=256, cutoffs=5)


if __name__ == "__main__":
    print(json.dumps(dict(aliases=alias_check(), derivative=derivative_identity(),
                          batch=experiment()), indent=2, sort_keys=True))
