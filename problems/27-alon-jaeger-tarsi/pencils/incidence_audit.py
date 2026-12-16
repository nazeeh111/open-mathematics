"""Independent ordered-cell audit of the subcode multiplicities.

The point-pair kernel is computed by sampling labelled points rather than
sets. Six directions in each pencil, and all six points of a line in the
projective plane, are labelled throughout. Only integer arithmetic is used.
"""
from itertools import product
from json import loads
from math import comb, factorial
from pathlib import Path


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


D = factorial(12)*factorial(27)
N = D * 10**46
R = range(19)


def fall(a, b):
    return 0 if b > a else factorial(a)//factorial(a-b)


def pair(g, j, h):
    denom = fall(g,j)*fall(36-g,j)
    check(D % denom == 0, 'common denominator')
    return D//denom * sum((-1)**(j-r)*comb(j,r)*fall(h,r)*
                         fall(g-h,j-r)**2*fall(36-2*g+h,r)
                         for r in range(j+1))


def polynomial(a):
    q = [1]
    for c in [4]*(18-a)+[-1]*a:
        q = [x+c*y for x,y in zip(q+[0], [0]+q)]
    return q


def table(rows, v, P, d):
    check(len(rows) == 19 and rows[0] == 0 and len(v) == 171, 'table size')
    check(all(type(x) is int for x in rows+v), 'split integers')
    K = [polynomial(a) for a in R]
    B = K[0]
    u = [D*x for x in rows]
    V = [[0]*19 for _ in R]
    it = iter(v)
    for i in range(1,19):
        for j in range(i,19):
            V[i][j] = V[j][i] = D*next(it)*(1+(i == j))
    t = 4*sum(x*y for x,y in zip(u,B))
    for a in R:
        y = [sum(x*z for x,z in zip(col,K[a])) for col in V]
        for b in R:
            w = 2*(sum(x*z for x,z in zip(y,K[b]))-u[a]-u[b])+P[a+b]
            dual = 2*(N*(a+b == 5)-5**18*V[a][b])
            if a+b == 0:
                t += w+dual
            elif a and b:
                cap = min(B[a],B[b])
                if d <= a+b < 36:
                    t += cap*min(0,w)
                if a+b >= 5:
                    t += cap*min(0,dual)
    return t


def six(total, size=6):
    if size == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in six(total-i, size-1):
                yield (i,)+rest


def check_file(rank, d, minimum, target):
    name = f'support{rank}-{d}-{minimum}.json'
    rows, v, terms, inc, corr = loads(Path(__file__).with_name(name).read_text())
    if rank == 2:
        check(13 <= minimum <= 15 and not inc and not corr, 'pencil problem')
    else:
        check(rank == 3 and 14 <= minimum <= 17, 'three-space problem')
    P = [0]*37
    edges = [[0]*37 for _ in range(19)]
    penalties = [[0]*37 for _ in range(19)]
    offset = 2*N*(35 if d == 9 else 57)
    for g,k,q in terms:
        check(all(type(x) is int for x in (g,k,q)), 'integral term')
        check(d <= g <= 12 and -g <= k and k and q >= 0, 'price')
        P[g] += D*q*(k if k > 0 else -1)
        if k > 0:
            offset += D*q*k*(k+1)//2
        for s in range(13,2*g+1):
            edges[g][s] += q*(D if k > 0 else 2*pair(g,-k,2*g-s))
    for g,s,q in inc:
        check(all(type(x) is int for x in (g,s,q)), 'integer penalty')
        check(d <= g <= 12 and 13 <= s <= 16 and q >= 0, 'incidence price')
        b = 1
        for t in range(18-s,s-g+1):
            b = b*(36-s+t)//t
        P[g] -= D*q*b
        penalties[g][s] += D*q
    numerator = table(rows, v, P, d)-4*offset
    peak = 0
    last = 13+rank
    for g in range(d,13):
        check(max(edges[g][last+1:]) <= 0, 'large unions')
    # The sum of the six weights is five times the support size.
    for s in range(minimum if rank == 2 else 13, last+1):
        for a in six(5*s-6*d):
            if max(a) > s-d:
                continue
            weights = tuple(x+d for x in a)
            pay = sum(edges[g][s] for i,g in enumerate(weights)
                      for h in weights[:i] if g == h)
            pay -= sum(sum(penalties[g][s:]) for g in weights)
            peak = max(peak,pay)
    if rank == 3:
        check(peak == 0, 'pencil charge')
        Z = [[0]*5 for _ in range(18)]
        for h,j,q in corr:
            check(all(type(x) is int for x in (h,j,q)), 'integer adjustment')
            check(minimum <= h <= 17 and 0 <= j <= h-13, 'adjustment')
            Z[h][j] += D*q
        for h in range(minimum,18):
            for supports in product(range(13,h+1), repeat=6):
                g = sum(supports)-5*h
                if g < d:
                    continue
                pay = sum(Z[h][h-t]*(5*t-6*g) for t in supports)
                # With one smallest pencil retained, count all later incidences.
                for t in sorted(supports)[1:]:
                    pay += sum(penalties[g][t:])
                peak = max(peak,pay)
        peak *= 31
    check(peak > 0 and 4*(target-1)*peak < numerator <= 4*target*peak, 'count')
    print(name, 'ordered check', target, 'margin', numerator-4*(target-1)*peak)


if __name__ == '__main__':
    for i, pair_of_bounds in enumerate([(155004,164441),(690595,812845),(8418366,5901460)]):
        for d,t in enumerate(pair_of_bounds, 9):
            check_file(2, d, 13+i, t)
    for i, pair_of_bounds in enumerate([(4416,7658),(9520,22778),(19047,52703),(32494,168134)]):
        for d,t in enumerate(pair_of_bounds, 9):
            check_file(3, d, 14+i, t)
