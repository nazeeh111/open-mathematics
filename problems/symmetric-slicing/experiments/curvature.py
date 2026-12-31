"""Exact Gaussian comparison. Polynomial order is low degree first."""
from fractions import Fraction as Q
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("failed scalar certificate")


def add(*polys):
    out = [Q(0)]*max(map(len,polys))
    for p in polys:
        for i,c in enumerate(p):
            out[i] += c
    return out


def scale(c,p):
    return [c*v for v in p]


def mul(p,q):
    out = [Q(0)]*(len(p)+len(q)-1)
    for i,r in enumerate(p):
        for j,s in enumerate(q):
            out[i+j] += r*s
    return out


def mono(k,c):
    return [Q(0)]*k+[c]


def power(x,n):
    return [comb(n,i)*x**i for i in range(n+1)]


def homogen(p,n):
    """(1-x)^n p((1+x)/(1-x))"""
    return add(*(scale(c,mul(power(Q(1),i),power(Q(-1),n-i)))
                 for i,c in enumerate(p) if c))


def positive(p,a,b):
    n = len(p)-1
    # First form p(a+(b-a)t), dividing its i-th coefficient by binom(n,i).
    v = [sum(comb(j,i)*p[j]*a**(j-i)*(b-a)**i for j in range(i,n+1))/comb(n,i)
         for i in range(n+1)]
    coeff = [sum(comb(j,i)*v[i] for i in range(j+1)) for j in range(n+1)]
    require(min(coeff)>0)
    return len(coeff)


def check():
    a,b,c,r = map(Q,(".295","1.66",".2",".46"))
    u = 1/(1+3*r*r/2)
    f = {0:a,3:3*b/8,12:3*c/2}
    W = add(*(mono(i+j,d*e/(2+Q(i+j,4))) for i,d in f.items() for j,e in f.items()))
    w = sum(W)
    slope = (sum(f.values())**2/2-w)/(sum(f.values())+r)
    require(w == Q(14146381,35420000) and w < Q(2,5))
    require(slope == Q(193684203,950672800))
    T = add([-b-c-r],mono(3,b),mono(8,r),mono(12,c))
    A = u*a*a
    B = add([2+slope*a],scale(2*a*u,T))
    C = add([1+w],scale(-1,W),mono(16,Q(-1)),scale(slope,T),scale(u,mul(T,T)))
    D = add(scale(4*A,C),scale(-1,mul(B,B)))
    require(all(x<=0 for x in D[1:]))
    require(sum(v*Q(2,5)**i for i,v in enumerate(D))>Q(77,1000))
    L = scale(16,[Q(0),Q(1),Q(0),Q(1,3),Q(-1,5)])
    J = add(homogen(B,12),scale(2*A,mul(power(Q(-1),12),L)))
    R = add(homogen(C,24),mul(homogen(B,24),L),scale(A,mul(power(Q(-1),24),mul(L,L))))
    require(R[0]==R[1]==0)
    pts = list(map(Q,("-3/7","-1/14","2/7","1")))
    counts = [positive(J,pts[0],pts[-1])]
    counts += [positive(R[2:],a,b) for a,b in zip(pts,pts[1:])]
    print(f"w={w} slope={slope} Bernstein counts={counts}")
    require(Q(59,312)-Q(85,39*12)==Q(7,936))
    print("elementary half-coefficient comparison has quadratic margin 7/936")


if __name__ == "__main__":
    check()
