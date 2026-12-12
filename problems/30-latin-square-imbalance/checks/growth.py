"""Cut comparisons and transversal extensions. Run with assertions enabled.

All checks of identities, constants and finite implications are exact.
The values at the end illustrate an asymptotic result.
"""
from fractions import Fraction as F
from itertools import permutations
from random import Random
from mixed import prime


def grid(P):
    n = len(P)
    ranks = list(range(n))
    assert all(sorted(x) == ranks for x in P)
    assert all(sorted(x) == ranks for x in zip(*P))
    D = [[sum(abs(a-b) for a,b in zip(x,y)) for y in P] for x in P]
    assert all(3*sum(row) == n**3 - n for row in D)
    E = [[3*x-n*(n+1) if i != j else 0 for j,x in enumerate(row)]
         for i,row in enumerate(D)]
    I3 = sum(abs(x) for i,row in enumerate(E) for x in row[i+1:])
    assert I3 == sum(max(0, x) for r in E for x in r)
    return E, I3


def part(a):
    return [[int(x > j) for x in a] for j in range(max(a, default=-1)+1)]


def bits(P, rows, s):
    vals = [P[i][s] for i in rows]
    return part(vals)+[[0]*len(rows) for _ in range(len(P)-1-max(vals,default=-1))]


def projection(bit):
    h = len(bit)//2
    return sum(bit[:h])-sum(bit[h:])


def compare(P, Q, first, second, cols, ks, signs, new):
    n,N,d = len(P),len(Q),len(first)
    assert n < N and len(second) == d and d%2 == 0
    assert len(set(cols)) == n and new not in cols
    assert all(len(set(K)) == len(K) == n for K in ks)
    assert len(set(first)) == len(set(second)) == d
    order = sorted(range(d), key=lambda j: Q[second[j]][new])
    first,second = ([r[i] for i in order] for r in (first,second))
    U,v = grid(P)
    V,w = grid(Q)
    lower = upper = cost = 0
    for s,t in enumerate(cols):
        left = bits(P, first, s)
        right = bits(Q, second, t)
        lower += 2*sum(projection(z)**2 for z in left)
        upper += 2*sum(projection(z)**2 for z in right)
        for k,l in enumerate(ks[s]):
            mismatches = sum(x ^ y ^ signs[s][k] for x,y in zip(left[k],right[l]))
            cost += mismatches**2
            assert abs(projection(left[k])-(-1)**signs[s][k]*projection(right[l])) <= mismatches
    base = 2*sum(projection(z)**2 for z in bits(Q,second,new))
    assert 6*base >= d*(d*d+2)
    assert abs(3*lower-n*(n+1)*d) <= 2*v
    assert 3*(upper+base) <= N*(N+1)*d + 2*w
    for r,t in [(0,1),(1,2),(2,3),(3,4),(22,27),(34,45),(99,100)]:
        assert r*(t-r)*(2*n*(n+1)*d-4*v) + t*(t-r)*d*(d*d+2) <= (
            t*(t-r)*(2*N*(N+1)*d+4*w)+12*r*t*cost)
    return cost


def cyclic(n):
    return [[(i+j)%n for j in range(n)] for i in range(n)]


def random_cases():
    rng = Random(8931)
    count = 0
    for n in range(1, 13):
        for N in (n+1,n+5,2*n+1):
            P = cyclic(n)
            Q = cyclic(N)
            for d in range(0,n+1,2):
                symbols = rng.sample(range(N),n+1)
                compare(P,Q,rng.sample(range(n),d),rng.sample(range(N),d),
                        symbols[:-1],[rng.sample(range(N),n) for _ in range(n)],
                        [[rng.randrange(2) for _ in range(n)] for _ in range(n)],symbols[-1])
                count += 1
    print("Arbitrary row, symbol and cut injections with optional reversals passed",count,"cases.")


def transport():
    total = 0
    for N in range(1,7):
        for m in range(N+1):
            f = list(range(m))
            for g in permutations(range(N),m):
                H = 0
                for k in range(N):
                    right = [y-x for x,y in zip(f,g) if x <= k < y]
                    left = [x-y for x,y in zip(f,g) if y <= k < x]
                    assert len(left)**2 <= sum(left) and len(right)**2 <= sum(right)
                    H += (len(left)+len(right))**2
                assert H <= 2*sum((x-y)**2 for x,y in zip(f,g))
                total += 1
    print("Squared cut counts and rank displacements checked for",total,"partial permutations.")


def folded(n):
    p = 2*n+1
    assert prime(p) and n%2
    def val(i,j):
        x = (i+1)*(j+1)%p
        return min(x,p-x)-1
    W = [[val(i,j) for j in range(n)] for i in range(n)]
    order = sorted(range(n),key=lambda i: W[i][i])
    P = [[W[i][j] for j in order] for i in order]
    assert all(P[i][i] == i for i in range(n))
    return P


def insert(P, z):
    n = len(P)
    f = lambda i: i+(i>=z)
    Q = [[f(x) for x in row]+[f(row[i])] for i,row in enumerate(P)]
    Q.append([f(P[i][i]) for i in range(n)]+[z])
    for i in range(n):
        Q[i][i] = z
    return Q


def extensions():
    cases = 0
    for n in [1,3,5,7,9,11,15,21,27,33,35,51,87]:
        perf = prime(2*n+1)
        P = folded(n) if perf else cyclic(n)
        E,old3 = grid(P)
        if perf:
            assert old3 == 0
        for z in sorted({0, n//2, n-1, n, *(range(n+1) if n<=11 else ())}):
            Q = insert(P,z)
            G,new3 = grid(Q)
            lift = lambda i: i+(i>=z)
            ks = [[lift(i) for i in range(n-1)] + [n] for _ in range(n)]
            cost = compare(P,Q,list(range(n-1)),list(range(n-1)),list(range(n)),
                           ks,[[0]*n for _ in range(n)],n)
            assert cost <= sum(abs(j-min(z,n-1)) for j in range(n)) <= n*(n-1)//2
            # Retain the extra cut at the omitted median in the new column.
            m = n//2
            rows = sorted(range(n),key=lambda i: P[i][i])
            rows.pop(m)
            weights = bits(Q,rows,n)
            assert abs(projection(weights[lift(m)])) == m
            floor = sum(projection(w)**2 for w in weights)
            assert floor >= sum(min(j,n-1-j)**2 for j in range(n))+m*m
            tighter = sum(abs(j-min(z,n-1)) for j in range(n) if j != m)
            lam = F(40,49)
            bound = F((n-1)*((n-1)**2+2),12)-F(n-1,6)*((n+1)*(n+2)-lam*n*(n+1))
            assert new3+lam*old3 >= 3*(bound+m*m-lam*tighter/(1-lam))
            # Direct grid change versus the cut and the two replaced entries.
            J = change = 0
            for i in range(n):
                for j in range(i):
                    D = sum((a < z) != (b < z) for a,b in zip(P[i],P[j]))
                    D += abs(Q[i][n]-Q[j][n])
                    for x,y in ((i,j),(j,i)):
                        D += abs(z-lift(P[y][x]))-abs(lift(P[x][x])-lift(P[y][x]))
                    assert G[i][j]-E[i][j] == 3*D-2*(n+1)
                    J += abs(G[i][j]-E[i][j])
                    change += G[i][j]-E[i][j]
            assert change == 0 and J <= old3+new3
            assert abs(new3-old3) <= J+sum(map(abs,G[n]))
            cases += 1
    print("Single-transversal extensions checked in",cases,"cases including interior insertions.")


def constants():
    n,N,d = 87,88,86
    def rhs(lam):
        return F(d*(d*d+2),12)-F(d,6)*(N*(N+1)-lam*n*(n+1))
    q = F(34,45)
    assert 6557 < (rhs(q)-F(10208,3))*(1-q)/q <= 6558
    q = F(22,27)
    assert 41143 < 3*(rhs(q)-q*3741/(1-q)) <= 41144
    for h in range(n):
        c = sum(abs(j-h) for j in range(n) if j != 43)
        assert c == 3741-h*(86-h)-abs(h-43) <= 3698
    q = F(40,49)
    assert 47262 < 3*(rhs(q)+43**2-q*3698/(1-q)) <= 47263
    assert F(7250,3*12**4) == F(3625,31104)
    def poly(t):
        return F(4,3)*t**3-F(7,12)*t**4
    assert poly(F(2,3)) == F(68,243)
    assert 4*F(5,12)**2-F(7,3)*F(5,12)**3 == F(2725,5184) > F(25,48)
    # Polynomial identities of degree at most eight.
    for j in range(9):
        for longer in (False,True):
            w = F(j,16)+F(int(longer),2)
            z,c = (1-w)/2,(1+3*w*w)/12
            def single(L):
                return (L-c)**3*(L-c+4*(1-L))
            if not longer:
                y = (single(z)+single(1-z))*12**4-7250
                assert y == w**2*(1320-1188*w**2-6264*w**4+162*w**6)
            else:
                y = (single(1-z)+(1-c)*(1-2*z-c)**3)*12**4-7250
                v = 2*w-1
                assert 128*y == sum(c*v**j for j,c in enumerate(
                    (111693,375828,-294072,-100332,13338,17820,-3456,-324,81)))
    print("Finite constants, extremal values and both polynomial identities passed.")


def couplings():
    # Discrete optimal pairings for the integrated positive part,
    # including threshold ties and degenerate variables.
    count = 0
    for m in range(1,6):
        for z in range(m+1):
            c = m*m-3*z*(m-z)
            for a in range(m):
                for b in range(m):
                    def seq(i):
                        return sorted(3*m*(abs(z-j)-abs(i-j)+abs(i-z)) for j in range(m))
                    x,y = seq(a),seq(b)
                    k = 2*c+3*m*(abs(a-z)+abs(b-z)-abs(a-b))
                    def loss(t):
                        return sum(max(0,i+j-k) for i,j in zip(x,t))
                    lo,hi = loss(reversed(y)),loss(y)
                    for t in permutations(y):
                        assert lo <= loss(t) <= hi
                        for u,v in zip(x,t):
                            assert max(0,u+v-k) == (max(u-k,0)+max(v-k,0)+
                                max(0,min(u,k)-max(k-v,0)))
                        count += 1
    print("Positive-part integrals and couplings checked in",count,"finite examples.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    constants()
    couplings()
    random_cases()
    transport()
    extensions()
    for n in (3,9,15,21,33,51,63,81):
        P = folded(n)
        assert grid(P)[1] == 0
        new3 = grid(insert(P,0))[1]
        print("End insertion from",n,"  3I =",new3,"  I/n^3 =",round(new3/(3*n**3),6))
