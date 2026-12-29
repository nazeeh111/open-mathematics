"""An isolated optimum of the low-noise coefficient for six fixed directions.

Every comparison uses outward-rounded fixed-point intervals or integers.
Run with no argument for the stored example. See the paper for the two
separation tests and the proof of global uniqueness.
"""
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys
from verify import pivot_test, read, vector, verify

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent/'four'))
from exact import SCALE, Interval, interval as iv, need, transpose, det, dot, check_pd, solve

ACTIVE = [(0, 2, 4), (1, 2, 4)]
FIXED = (0, 1, 2, 3)
# Approximate starting data in units of 10^(-12). No accuracy assumed.
START = [-549550154874, 191814165999, -509826677792, -633465635699,
         9387791096, 11888117257, 649979273312]
I = [[int(i == j) for j in range(4)] for i in range(4)]


def inverse(a):
    return transpose([solve(a, [int(k == i) for k in range(len(a))])
                      for i in range(len(a))])


def outer(x):
    return [[a*b for b in x] for a in x]


def mv(a, x):
    return [dot(row, x) for row in a]


def tr(a):
    return sum(r[i] for i, r in enumerate(a))


def combine(*pairs):
    return [[sum(c*a[i][j] for c, a in pairs) for j in range(4)] for i in range(4)]


def gram(rows):
    out = []
    for i in range(4):
        line = []
        for j in range(4):
            lo, hi = 0, 0
            for r in rows:
                p, q = r[i]*r[j]*SCALE, dot(r, r)
                lo += p//q
                hi -= (-p)//q
            line.append(Interval(lo, hi))
        out.append(line)
    return out


def sqrt(x):
    need(iv(x).lo > 0, 'positive square root')
    return Interval(isqrt(iv(x).lo*SCALE), isqrt(iv(x).hi*SCALE)+1)


def midpoint(x):
    i = (iv(x).lo+iv(x).hi)//2
    return Interval(i, i)


def fixed_score(rows):
    best = [rows[i] for i in FIXED]
    lo, hi = 0, SCALE
    need(pivot_test(best, lo, SCALE) and not pivot_test(best, hi, SCALE), 'initial interval')
    while hi-lo > 1:
        mid = (lo+hi)//2
        if pivot_test(best, mid, SCALE):
            lo = mid
        else:
            hi = mid
    for b in combinations(range(6), 4):
        if b != FIXED:
            need(pivot_test([rows[i] for i in b], hi, SCALE), 'nonminimal fixed block')
    return Interval(lo, hi)


def risk_matrix(M, risk):
    return combine((1, [mv(M, r) for r in transpose(M)]),
                   (4*risk-tr(M), combine((1, I), (1, M))))


def system(M, forms, y):
    x, lam, risk = y[:4], y[4:6], y[6]
    E = [combine((1, f), (-1, I)) for f in forms]
    T = combine((1, risk_matrix(M, risk)), *zip(lam, E, strict=True))
    f = [dot(x, x)-1, *(dot(x, mv(a, x))-1 for a in forms), *mv(T, x)]
    derivative = [[2*t for t in mv(a, x)] + [0]*3 for a in [I]+forms]
    last = [mv(a, x) for a in E] + [mv(combine((4, I), (4, M)), x)]
    derivative += [r+list(c) for r, c in zip(T, transpose(last), strict=True)]
    return f, derivative


def certify_root(M, forms):
    y = [iv(i)/10**12 for i in START]
    for _ in range(3):
        f, jac = system(M, forms, y)
        y = [midpoint(a-b) for a, b in zip(y, solve(jac, f), strict=True)]
    f, jac = system(M, forms, y)
    R = [[midpoint(a) for a in r] for r in inverse(jac)]
    radius = SCALE//10**32
    box = [Interval(c.lo-radius, c.hi+radius) for c in y]
    _, full = system(M, forms, box)
    for i, r in enumerate(R):
        need(2*abs(dot(r, f)).hi < radius, 'large residual')
        total = sum(abs(int(i == j)-dot(r, col)).hi for j, col in enumerate(transpose(full)))
        need(2*total < SCALE, 'large derivative defect')
    return box


def check_form(rows, t, x, K):
    # A fixed null vector of this three-row block, oriented toward x.
    v = [(-1)**j * det([r[:j]+r[j+1:] for r in rows]) for j in range(4)]
    need(all(dot(v, r) == 0 for r in rows), 'cofactor')
    size = sqrt(iv(dot(v, v)))
    u = [iv(s)/size for s in v]
    if dot(x, u).sign() < 0:
        u = [-s for s in u]
    need(dot(x, u).lo > 0, 'null orientation')
    w = [a+t*b for a, b in zip(u, x, strict=True)]
    check_pd(combine((100, outer(w)), (-1, K)))


def near_direction(x, forms):
    # Move slightly inward before rounding. The integer result is checked below.
    steps = []
    for a in forms:
        v = [b-c for b, c in zip(mv(a, x), x, strict=True)]
        norm = sqrt(dot(v, v))
        steps.append([s/norm for s in v])
    toward = [sum(z) for z in zip(*steps, strict=True)]
    return [midpoint(s*10**15+100000*w).lo//SCALE for s, w in zip(x, toward, strict=True)]


def noise(rows, a):
    return tr(inverse(gram(rows+[a])))/4


def display(x, places=14):
    unit = SCALE//10**places
    return f'[{x.lo//unit}, {-((-x.hi)//unit)}] / 10^{places}'


def prove(case):
    verify(case)
    rows = case['fixed']
    need(len(rows) == 6 and len(rows[0]) == 4, 'expected six four-dimensional directions')
    t = fixed_score(rows)
    z = t*t
    G = gram(rows)
    check_pd(G)
    M = inverse(G)
    forms = []
    for b in combinations(range(6), 3):
        ds = [rows[i] for i in b]
        need(pivot_test(ds, t.hi, SCALE), 'singular transverse block')
        if b in ACTIVE:
            forms.append(inverse(combine((z, I), (-1, gram(ds)))))
    y = certify_root(M, forms)
    x, risk = y[:4], y[6]
    need(y[4].lo > 0 and y[5].lo > 0, 'multiplier sign')
    K = risk_matrix(M, risk)
    use = near_direction(x, forms)
    vector(use, 4)
    for b in combinations(range(6), 3):
        ds = [rows[i] for i in b]
        if b in ACTIVE:
            check_form(ds, t, x, K)
        else:
            check_pd(combine((1, gram(ds)), (1, outer(x)), (-z, I)))
        need(pivot_test(ds+[use], t.hi, SCALE), 'rounded direction loses the optimum')
    j0 = noise(rows, case['initial'])
    j1 = noise(rows, case['added'])
    j2 = noise(rows, use)
    need(risk.hi < j2.lo and (j2-risk).hi < SCALE//10**10, 'rounding loss')
    need(100*j2.hi < 92*j0.lo and j1.lo > j0.hi, 'expected ordering')
    return dict(t=t, risk=risk, point=y, use=use, initial=j0, including=j1, rounded=j2)


if __name__ == '__main__':
    result = prove(read(BASE/'certificates'/'random4.json.gz' if len(sys.argv) == 1
                        else Path(sys.argv[1])))
    for key in ('t', 'initial', 'including', 'risk', 'rounded'):
        print(key, display(result[key]))
    print('box center scaled by 10^60', *[midpoint(i).lo for i in result['point']])
    print('direction', result['use'])
