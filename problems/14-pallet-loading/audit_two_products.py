"""Independent exact checks for rank-two price costs and projection bounds."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random
import two_products as source

stats = Counter()
rng = Random(90724)


def check(condition, *detail):
    if not condition:
        raise ValueError(*detail or ('price test failed',))


def scalar(a,b,i,j):
    """Check the proof algebra, including the signed Schur box bounds."""
    rs = [K%(a//gcd(a,b)) for K in (i,j)]
    if not all(rs):
        return
    sign = -1 if (i*b)%a+(j*b)%a<=a else 1
    values=[]
    for K,r in zip((i,j),rs):
        h = F(K-2*r,2*r)
        m,p = h+1,2*h+1
        T = (K-r)*b//a
        L = (r*b+(a-1 if sign==1 else 0))//a
        e = F(a*L-r*b,r*b)
        rho = F(L,T)
        check(0<=rho<=1 and h>0)
        check(e==p*rho-1 and e*sign>0)
        check(r*b+T*a==K*b and (T-L)*a+r*b==K*b-L*a)
        check(p*(1+rho)-e==2*m)
        values.append((h,m,p,rho,e))
    (h,m,p,r,e),(g,n,q,s,f) = values
    if max(r,s)==1:
        stats['endpoint one']+=1
        return
    if min(r,s)==0:
        stats['endpoint zero']+=1
    x,y = r/(1-r),s/(1-s)
    R = 2*h*g+h+g
    check(x<=R*(2+2*y*(1+x)) and y<=R*(2+2*x*(1+y)))
    for delta,u0,v0,w in ((F(e*f*b,4*a),0,0,0),(F(1,7),1,0,1),
                           (F(1,19),0,1,1),(F(1,23),2,7,11)):
        u1,v1 = F(w-u0,2),F(w-v0,2)
        u,v = u0+u1,v0+v1
        M = m*n*b/a-delta
        A,B = (m*u+p*delta)/h,(n*v+q*delta)/g
        Q = R*w+q*m*u0+p*n*v0
        G = (p*q*delta+Q/2)/(h*g)
        check(h*g*G==p*q*delta+m*n*u0+p*n*v-m*u)
        check(h*g*G==p*q*delta+m*n*v0+q*m*u-n*v)
        check(G>=A+B and G>0 and R*w+n*u0+m*v0<=Q)
        C = (e*f*M+h*(1+r)*f*A+g*(1+s)*e*B-h*g*(1+r)*(1+s)*G)/(m*n)
        check(C==(e*f*b/a-4*delta)-(1-r)*(1-s)*(
                 (1+2*x)*u+(1+2*y)*v+(1+2*x)*(1+2*y)*(u0+v0)/2))
        check((1+2*x)*u+(1+2*y)*v+(1+2*x)*(1+2*y)*(u0+v0)/2
              -x*u0-2*y*u1-y*v0-2*x*v1==w+(1+x)*(1+2*y)*u0+(1+y)*(1+2*x)*v0)
        stats['algebra checks']+=1
        if w and i+j==21 and b==a+1:
            for X,Y,Z,T in product((-x*u0,u0),(-x*u1,u1),(-y*v0,v0),(-y*v1,v1)):
                dX,dY = 2*y*(u1-Y),2*x*(v1-T)
                check(2*h*g*max(0,-X*Z)<=Q*max(x,y)*u0)
                check(2*n*max(0,X*T)<=n*u0*(w+dY))
                check(2*m*max(0,Y*Z)<=m*v0*(w+dX))
                check(2*max(0,-Y*T)<=R*w*(w+dX+dY))
                stats['Schur corners']+=1
    stats['down' if sign<0 else 'up'] += 1


def literal(A,B,a,b,p):
    # Assemble prices independently from residue classes and their count lists.
    count_a = Counter(i%a for i in range(A))
    count_b = Counter(i%a for i in range(B))
    selected = max if A%a+B%a<=a else min
    first = {i for i,w in count_a.items() if w==selected(count_a.values())}
    last = {j for j,w in count_b.items() if w==selected(count_b.values())}
    I,J = a-len(first),a-len(last)
    U = [[0 if i in first and j in last else
          I if i in first else J if j in last else I+J-a for j in range(a)]
         for i in range(a)]
    for k in range(a):
        check(sum(U[k])==sum(row[k] for row in U)==I*J)
    z = I*J*b
    total = sum(count_a[i]*count_b[j]*U[i][j] for i,j in product(range(a),repeat=2))
    check(F(total,z)==p.value)
    pref = [[0]*(B+1) for _ in range(A+1)]
    for i,j in product(range(A),range(B)):
        pref[i+1][j+1] = pref[i][j+1]+pref[i+1][j]-pref[i][j]+U[i%a][j%a]
    for w,h in ((a,b),(b,a)):
        for x in range(A-w+1):
            for y in range(B-h+1):
                check(pref[x+w][y+h]+pref[x][y]-pref[x+w][y]-pref[x][y+h]==z)
                stats['literal placements'] += 1
    for j in range(12):
        x,X = sorted(rng.choices(range(A+1),k=2))
        y,Y = sorted(rng.choices(range(B+1),k=2))
        check(p.box(x,y,X,Y)==F(pref[X][Y]+pref[x][y]-pref[X][y]-pref[x][Y],z))
        stats['literal boxes'] += 1
    stats['literal boards'] += 1


def valid(a,b,K):
    return any((K-r)*b%a==0 for r in range(1,(K+1)//2))


def checks(a,b,i,j,small):
    A,B = i*b,j*b
    dims = (A,B,a,b)
    p = source.bound(*dims,1)
    if small:
        expected = A%a==0 or B%a==0 or (valid(a,b,i) and valid(a,b,j))
        check((p is not None)==expected,dims)
    if p is None:
        stats['unmatched'] += 1
        return
    check(source.verify(*dims,1,p))
    check(source.verify(B,A,b,a,1,p._replace(X=B,Y=A)))
    check(not source.verify(*dims,1,p._replace(X=False)))
    check(not source.verify(*dims,1,tuple.__new__(source.Price,())))
    check(p.value<=p.area)
    n = int(p.value)
    check(source.decide(*dims,n+1) is False)
    check(source.decide(*dims,n) is (True if p.grid else None))
    stats['grid' if p.grid else 'congruence'] += 1
    if not p.grid:
        scalar(a,b,i,j)
        if small and A<=96 and B<=96 and (i+j)%3==0:
            literal(A,B,a,b,p)
    for w,h in ((a,b),(b,a)):
        if A<w or B<h:
            check(p.grid)
            continue
        x,y = rng.randrange(A-w+1),rng.randrange(B-h+1)
        check(p.box(x,y,x+w,y+h)==1)
    stats['max wall bits'] = max(stats['max wall bits'],A.bit_length(),B.bit_length())


if __name__ == '__main__':
    for a in range(2,12):
        for b in sorted({1,max(1,a-2),a-1,a,a+1,a+2,2*a-1,3*a+1}):
            for i,j in product(range(1,19),repeat=2):
                checks(a,b,i,j,True)
    for j in (16,65,291,1000,4097):
        a=2**j+3
        for b in (a-1,a+1,2*a-1,3*a+1):
            for k,l in ((1,1),(2,1),(5,7)):
                checks(a,b,k*a+1,l*a+1,False)
    print('All checks passed')
    for k,v in sorted(stats.items()):
        print(k,v)
