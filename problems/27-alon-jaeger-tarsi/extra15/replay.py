"""Two- and three-block inequalities for a first one-extra failure of rank 15."""
from itertools import product
from math import comb
from pathlib import Path
import json


def matrix(n):
    return [[sum((-1)**h * 4**(i-h) * comb(a,h) * comb(n-a,i-h)
                 for h in range(i+1)) for a in range(n+1)] for i in range(n+1)]


def evaluate(m, l, rho, name):
    n, scale = 15, 10**32
    I, J, K = range(n+1), range(m+1), range(l+1)
    A, B, C = map(matrix, (n,m,l))
    u, v, y = json.loads(Path(__file__).with_name(name).read_text())
    if ([len(u),len(v),len(y)] != [16,(l+1)*(m+1),16*(l+1)*(m+1)]
            or any(type(t) is not int for t in u+v+y) or u[0] or v[0]):
        raise ValueError("Multiplier shape")
    # Treat the two-block system as a special case with empty middle block.
    V = dict(zip(product(J,K),v))
    Y = dict(zip(product(I,J,K),y))
    value = sum(u[i]*A[i][0] for i in I)
    for j,k in product(J,K):
        q,r = divmod(C[k][0]+4*C[k][rho], 5)
        if r:
            raise ValueError("Nonintegral margin")
        value += V[j,k]*B[j][0]*q
    first = {(a,j,k): sum(A[i][a]*Y[i,j,k] for i in I) for a,j,k in product(I,J,K)}
    second = {(a,b,k): sum(B[j][b]*first[a,j,k] for j in J) for a,b,k in product(I,J,K)}
    for a,b,c in product(I,J,K):
        p = sum(C[k][c]*second[a,b,k] for k in K) - u[a] - V[b,c]
        t = a+b+c
        r = scale*int(t == 5) - 5**n*Y[a,b,c]
        if t == 0:
            value += p+r
        elif a == 0:
            if b == 0 and c == rho:
                value += 4*r
        elif b+c:
            cap = B[b][0]*C[c][0]
            if 9 <= t < 31 and (not m or c != 1):
                value += min(0,p)*min(A[a][0],cap)
            if t >= 5 and (not m or (a+b >= 2 and (t > 6 or c <= 1))):
                value += min(0,r)*min(5*A[a][0],cap)
    return value


if __name__ == "__main__":
    values = [evaluate(0,16,r,"two.json") for r in range(6,17)]
    if min(values) != values[0] or values[0] != 1342498256701784781611981319441408:
        raise ValueError(values)
    full = evaluate(11,5,5,"three.json")
    if full != 17852229896632186901413514315570688 or full <= 176*10**32:
        raise ValueError(full)
    print("Rank 15, two blocks, minimum", min(values), "/", 10**32)
    print("Rank 15, three blocks", full, "/", 10**32)
    print("Required vs allowed circuits", (full + 4*10**32-1)//(4*10**32), 31*(30//4)//5)
