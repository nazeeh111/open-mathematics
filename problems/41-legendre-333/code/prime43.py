"""Frobenius arithmetic for the determinant criterion at conductor 333.

All polynomials have coefficients in F_167. G[k] is the product of
1 - xi^r T over the coset 38^k <2>. The auxiliary symbol is evaluated
in both factors of Phi_43 at once.
"""
from itertools import product
from math import gcd
from separation import require

P=167
G0=[1,25,158,16,21,147,159,97,153,129,166,95,76,98,56,137,39,25,23,
    118,57,103,85,59,120,81,77,80,57,47,49,41,112,138,60,33,1]


def order(x,n):
    return next(i for i in range(1,n+1) if pow(x,i,n)==1)


def cosets():
    return [[pow(38,k,333)*pow(2,i,333)%333 for i in range(36)] for k in range(6)]


def factors(groups):
    # Work at a root of the reciprocal polynomial, with basis
    # 1, xi, ..., xi^35. Check that its 36 conjugates are primitive.
    v=[1]+[0]*35
    terms=[]
    for _ in range(333):
        terms.append(v)
        a=[0]+v[:35]
        v=[(x-v[-1]*y)%P for x,y in zip(a,G0[:0:-1])]
    require(v==terms[0] and terms[111]!=v and terms[9]!=v,'order of xi')
    # A divisor of X^333-1 of that order could in principle be reducible.
    # Check that its entire root set is primitive by verifying Phi_333.
    for j in range(36):
        require(sum(terms[9*k][j] for k in range(37))%P==0,'order at 9')
        require((terms[222][j]+terms[111][j]+terms[0][j])%P==0,'order at 111')
    out=[]
    for row in groups:
        # Expand the product as a polynomial in T with coefficients in
        # F_167[xi] by accumulating exponents modulo 333, then evaluating.
        a=[[1]+[0]*332]
        for r in row:
            a.append([0]*333)
            for j in range(len(a)-1,0,-1):
                prev=a[j-1]
                a[j]=[(v-u)%P for v,u in zip(a[j],prev[-r:]+prev[:-r])]
        coeff=[]
        for poly in a:
            value=[sum(q*b for q,b in zip(poly,c))%P for c in zip(*terms)]
            require(not any(value[1:]),'Frobenius fixed')
            coeff.append(value[0])
        out.append(coeff)
    require(out[0]==G0 and all(out[i+3]==out[i][::-1] for i in range(3)),'orientation')
    return out


def times(a,b):
    v=[0]*43
    for j,s in enumerate(a):
        for k,t in enumerate(b):
            v[(j+k)%43]+=s*t
    return [(x-v[-1])%P for x in v[:-1]]


def power(a,n):
    z=[1]
    while n:
        if n%2:z=times(z,a)
        n//=2
        if n:a=times(a,a)
    return z


def symbol(g):
    # Reducing the exponents modulo 43 changes only a 43rd power.
    f=[1]
    for k,r in enumerate(g):f=times(f,power(r,pow(7,-k,43)))
    e=[1]
    for i in range(1,43):
        v=[0]*43
        for j,b in enumerate(f):v[i*j%43]=b
        e=times(e,power(v,pow(i,-1,43)))
    y=power(e,(P**21-1)//43)
    require(y==power([0,1],32),'auxiliary symbol at residue degree 21')
    require(power(y,12)==power([0,1],40),'symbol at residue degree 252')


def verify():
    require(order(P,333)==36 and P*2%333==1 and order(P,43)==21,'orders')
    require(order(7,43)==6 and order(38,333)==6,'generators')
    groups=cosets()
    chi={a:pow(7,k,43) for k,row in enumerate(groups) for a in row}
    require(len(chi)==216 and chi[332]==42 and sum(a*c for a,c in chi.items())%43==0,
            'first order term')
    require(chi[112]==6 and chi[2*pow(38,-1,333)%333]==pow(7,-1,43),'kernel values')
    for d in (9,111):
        require(any(a%d==1 and c!=1 for a,c in chi.items()),'primitive character')
    symbol(factors(groups))
    solutions={s for s in product(range(-1,2),repeat=3) if sum(c*x for c,x in zip(s,(1,7,6)))%43==0}
    require(solutions=={(0,0,0),(1,-1,1),(-1,1,-1)},'divisor support')
    print('conductor 333: verified six factors, symbol 40 at 167, and all 27 divisor choices')


if __name__=='__main__':
    verify()
