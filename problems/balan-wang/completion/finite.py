"""Integer enclosures for the positive-noise comparison in completion.tex.

Use the same fixed-point arithmetic as the root certificate. No empirical
risk estimates enter the inequalities. The two arrays use integer directions.
"""
from itertools import combinations

from optimal import (BASE, I, SCALE, Interval, check_pd, combine, det, dot, gram,
                     inverse, iv, need, outer, prove, read, sqrt, tr, transpose)

J = range(7)
pi = iv(314)/100
h = iv(2)/5


def mm(a, b):
    return [[dot(x, y) for y in transpose(b)] for x in a]


def principal(m, ids):
    return [[m[i][j] for j in ids] for i in ids]


def square(x):
    return x*x


def max_box(*values):
    return Interval(max(iv(x).lo for x in values), max(iv(x).hi for x in values))


def upper(x):
    return -(-iv(x).hi//SCALE)


def bound(rows, plus):
    """Upper deviation for the joint row, lower deviation for the original."""
    P = iv(1) if plus else iv(11)/10
    G = gram(rows)
    check_pd(combine((1, G), (-1/square(P), I)))
    A = [[iv(z)/sqrt(dot(r, r)) for z in r] for r in rows]
    B = mm(inverse(G), transpose(A))
    H = mm(A, B)
    R, L = mm(A, transpose(A)), mm(transpose(B), B)
    T = [[int(i == j)-H[i][j] for j in J] for i in J]
    costs = {}
    for k in range(1, 4):
        for U in combinations(J, k):
            t, ell = principal(T, U), principal(L, U)
            check_pd(t)
            matrix = mm(inverse(t), ell)
            a = tr(matrix)
            v = sqrt(det(principal(R, U))*det(t))
            q = square(P+2*sqrt(a))
            costs[U] = v, q, a
            if plus and k == 3:
                part = [A[i] for i in U]
                E = mm(transpose(part), mm(t, part))
                # The three nonzero eigenvalues equal those of t^(1/2) R_U t^(1/2).
                invt = inverse(t)
                test = [[R[i][j]-square(iv(5)/100)*invt[r][s]
                         for s, j in enumerate(U)] for r, i in enumerate(U)]
                check_pd(test)
                for j in J:
                    if j not in U:
                        check_pd(combine((1, E), (1, outer(A[j])), (-iv(18)/10000, I)))

    qmax = max_box(*(costs[(i,)][1] for i in J))
    first, second, third, fourth = map(iv, (0, 0, 0, 0))
    b = [sqrt((1-T[i][i])/T[i][i]) for i in J]
    for i in J:
        # Regression of (L g)_i on g_i and W_i.
        ell, r = L[i][i], b[i]
        c = sqrt(sum(square(L[i][j]) for j in J if i != j))
        f = sqrt(square(c)-square(ell/r))
        one = h*c/2 + 4*h*f*(square(r)/4 + h*h*r)
        if plus:
            one += 4*ell*(2*h*square(r)*r/3+h*r+h*square(r)/4+iv(1)/5)
        else:
            one += 4*h*ell/3
        first += one/(2*pi)

    for i, j in combinations(J, 2):
        area = sqrt(det(principal(R, (i, j))))
        second += 9*(qmax if plus else square(P))/(16*pi*area)
        for f, k in [(i, j), (j, i)]:
            q = costs[(f,)][1] if plus else square(P)
            second += 9*q*(b[f]+abs(T[f][k])/T[f][f])/(16*pi*area)

    for U, (v, q, a) in costs.items():
        k = len(U)
        if k == 1:
            continue
        if k == 2:
            for j in J:
                if j not in U:
                    volume = sqrt(det(principal(T, U))*det(principal(R, (*U, j))))
                    third += 3*(q if plus else square(P))/(2*volume)
        if not plus:
            if k == 2:
                second += 2*tr(L)/(64*v)
            else:
                third += 209*square(P)/(32*v)
            continue
        w = (k+1)*a/(2*k*(k+2))
        m1, m2 = (4, 8) if k == 2 else (15, 39)
        piece = 4*(w*m2+h*P*sqrt(w)*m1)/(2**(2*k+2)*v)
        if k == 2:
            second += piece
        else:
            third += piece
    if not plus:
        fourth = 693*qmax*square(qmax)/64
    return [upper(x) for x in (first, second, third, fourth)]


def certify():
    problem = read(BASE/'certificates'/'random4.json.gz')
    example = prove(problem)
    rows = problem['fixed']
    low = bound(rows+[problem['initial']], False)
    high = bound(rows+[example['use']], True)
    print('original lower deviation', low)
    print('joint upper deviation', high)
    caps = ([1, 32, 11000, 300000], [4, 330, 48000, 0])
    for actual, limits in zip((low, high), caps, strict=True):
        need(all(x <= y for x, y in zip(actual, limits, strict=True)), 'table bound')
    # E[chi^2 1_{chi>12}] <= 7*2^(9/2)*exp(-36) < 160 / 2.7^36.
    need(160*10**36*100**2*10**9 < 27**36*5**2, 'tail')
    need(example['t'].lo*20 > SCALE, 'threshold')
    margin = example['initial']-example['rounded']-iv(1)/10**9
    for i, (a, b) in enumerate(zip(*caps, strict=True), 1):
        margin -= iv(a+b)/200**i
    print('lower endpoint of scaled difference, millionths', margin.lo//(SCALE//10**6))
    need(margin.lo*1000 > 15*SCALE, "finite comparison")
    return low, high, margin


if __name__ == '__main__':
    certify()
