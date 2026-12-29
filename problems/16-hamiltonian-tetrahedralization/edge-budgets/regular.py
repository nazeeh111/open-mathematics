"""Adjacent-hinge checks for the height vectors in the final section."""
from fractions import Fraction as F
from graft import A, B, UP, shifted, full, change, rows, heights, spacing, delta


def lift(P, k, flat):
    """Use parameters at the simultaneous wall."""
    f, _ = heights(k)
    n = 36*k
    y = [F(P[i][2], P[i][0]) for i in range(n+1)]
    z = [f[i]-y[i] for i in range(n+1)]
    h = list(map(F, f))
    pairs = []
    for j in range(k):
        if j in (0, k-1):
            start = 36*j+(9 if not j else 18)
            t, u = [shifted(q, start) for q in UP[6:]]
            a, b = [-F(delta(z, *v), delta(f, *v)) for v in (t, u)]
            d = 8*(a-b)/(a+b)
            assert 0 < d < 1
            h[start+8] += d
        else:
            start = 36*j
            t, u = [shifted(q, start) for q in ((0, 9, 18), (0, 18, 36))]
            a, b = [-F(delta(z, *v), delta(f, *v)) for v in (t, u)]
            d = (a/b-1)/2
            assert 0 < d < F(1, 10)
            W = 9*(spacing(n)+16)
            for offset in range(19):
                h[start+offset] -= W*d*min(offset, 18-offset)/9
        pairs.append(((A,)+t, (A,)+u))
    if flat:
        h[0] -= F(1, 10**6)
    assert all(delta(h, i-1, i, i+1) > 0 for i in range(1, n))
    return h, y, z, pairs


def verify(k, flat, P=None):
    P = rows(k, flat) if P is None else P
    h, y, z, pairs = lift(P, k, flat)
    ties = set()
    for pole, data in ((A, z), (B, y)):
        tets = [t for t in full(k) if t[0] == pole and t[1] >= 0]
        split = {(t[1], t[3]): t for t in tets}
        assert len(tets) == len(split)
        for t in tets:
            a, b, c = t[1:]
            ratio = -F(delta(h, a, b, c), delta(data, a, b, c))
            assert ratio > 0
            for e in ((a, b), (b, c)):
                if e not in split:
                    continue
                u = split[e]
                value = -F(delta(h, *u[1:]), delta(data, *u[1:]))
                assert ratio >= value
                if ratio == value:
                    ties.add(frozenset((t, u)))
    assert ties == {frozenset(pair) for pair in pairs}
    assert len(set().union(*ties)) == 2*k
    for C, D in pairs:
        assert len(change(P, C, D)) == 3
    return pairs


if __name__ == "__main__":
    for n in (4, 5, 8, 17):
        for f in (True, False):
            s = verify(n, f)
            print("groups", n, "flat", f, "simultaneous ties", len(s))
