"""Second verification. Direct root sums, then column elimination at another prime."""
from fractions import Fraction as Q
from math import factorial, gcd
from pathlib import Path
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions")
n = 333
scale = 10**10
steps = [i for i in range(n) if i%9 in (1,4,7) and i%37 in (1,36,17)]
assert sorted(steps)==[1,73,91,112,184,202,223,295,313]
a,b = [[1 if y=='+' else -1 for y in t]
       for t in Path(__file__).with_name('signs.txt').read_text().split()]
assert len(a)==len(b)==333 and sum(a)==sum(b)==1
pairs = [(u,t) for u in (a,b) for t in steps]


def cis():
    # pi/4 = atan(1/2)+atan(1/3). Each alternating series ends on a
    # negative term. At most the next term is missing.
    lower = sum(Q(4*(-1)**k,d**(2*k+1)*(2*k+1)) for d in (2,3) for k in range(40))
    pi = Q(314159265358979323846,10**20)
    assert pi<lower and lower+Q(8,81*2**81)<pi+Q(1,10**20)
    co,si = [],[]
    for j in range(n//2+1):
        x = 2*j*pi/n
        values = [x**k * (-1)**(k//2) / factorial(k) for k in range(40)]
        for dest,terms in [(co,values[::2]),(si,values[1::2])]:
            mid = sum(terms)*scale
            z = round(mid)
            assert abs(z-mid)+scale*(Q(1,10**20)+x**40/factorial(40))<1
            dest.append(z)
    return co+co[-1:0:-1], si+[-x for x in si[-1:0:-1]]


def real_test():
    c,s = cis()
    def upper(w,k):
        u = sum(v*c[i*k%n] for i,v in enumerate(w))
        v = sum(t*s[i*k%n] for i,t in enumerate(w))
        return (abs(u)+n)**2+(abs(v)+n)**2
    def lower(w,k):
        u = sum(v*c[i*k%n] for i,v in enumerate(w))
        v = sum(t*s[i*k%n] for i,t in enumerate(w))
        return max(0,abs(u)-n)**2+max(0,abs(v)-n)**2
    assert lower(a,23)+lower(b,23)>1700*scale**2
    assert upper(a,23)+upper(b,23)<1701*scale**2
    upper_bounds = {(i,k):upper(w,k) for i,w in enumerate((a,b)) for k in range(1,n)}
    high = max(sum(upper_bounds[i,k*t%n]**2 for t in steps for i in (0,1))
               for k in range(1,n))
    low = sum(lower(w,23*t%n)**2 for w,t in pairs)
    assert 217720*18*scale**4<low<=high<217721*18*scale**4
    print("Direct sine and cosine bounds verified.",flush=True)


p = 3331
z = 2422
assert all(p%d for d in range(2,58))
assert {i for i in range(1,n+1) if pow(z,i,p)==1}=={n}


def dimension(vectors):
    space = {}
    for row in vectors:
        row = [x%p for x in row]
        for j in range(len(row)-1,-1,-1):
            if row[j]:
                if j in space:
                    r = row[j]
                    row = [(v-r*w)%p for v,w in zip(row,space[j])]
                else:
                    inv = pow(row[j],p-2,p)
                    space[j] = [x*inv%p for x in row]
                    break
    return len(space)


def independent_columns():
    def val(w,t):
        u = pow(z,t,p)
        r = 0
        for v in reversed(w):
            r = (u*r+v)%p
        return r
    table = [[val(w,i*t) for i in range(n)] for w,t in pairs]
    assert all(0 not in row for row in table)
    points = list(range(37,1,-1))
    for f in (0,1):
        rank = dimension([v[i]*v[f-i] for i in points] for v in table)
        assert rank == (16 if f==0 else 18)
    # Eliminate the block at 37. Divide each remaining vertex column
    # indexed by (i,u) by the nonzero entry V_i(u).
    def columns():
        for v in table:
            for i in points[1:]:
                yield [v[1-j-k]*(v[k]*(i==j)-v[j]*(i==k))
                       for j,k in combinations(points,2)]
    assert dimension(columns())==630
    print("Column ranks 16, 18 and 630 verified modulo",p,flush=True)


def margins():
    def c(x,d):
        return sum(v*x[(i+d)%len(x)] for i,v in enumerate(x))
    for d in [1,3,9,37,111]:
        x,y = [[sum(w[i::d]) for i in range(d)] for w in (a,b)]
        assert all(c(x,j)+c(y,j)==668*(j==0)-666//d for j in range(d))
    table = [[c(x,i) for i in range(n)] for x in [a,b]]
    for j in range(1,n):
        r = sum(v[j] for v in table)
        if gcd(j,333)>1:
            assert r==-2
        aa = [v[j*pow(t,-1,n)%n]+1 for v in table for t in steps]
        assert sum(aa)==0 and sum(x*x for x in aa)<=7048
    assert c(a,2)+c(b,2)==14
    print("Sign input, lag means and proper projections verified.")


if __name__=='__main__':
    margins()
    real_test()
    independent_columns()
