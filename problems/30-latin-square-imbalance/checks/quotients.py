"""Integer checks for the Euclidean sums, including composite denominators."""
from fractions import Fraction
from itertools import combinations
from math import gcd, cos, pi, isqrt, fsum


def euclid(N,c):
    """The five entries are q, r, sign, next quotient, quotient of cq-sign*r by N."""
    a, r, z, q, sign = N, c, 0, 1, 1
    pairs=[]
    while r:
        k,b = divmod(a,r)
        assert a*q + r*z == N and (c*q-sign*r) % N == 0
        assert N == k*r*q + b*q + r*z
        assert k*r*q <= N <= (k+2)*r*q
        pairs.append((q,r,sign,k,(c*q-sign*r)//N))
        a,r,z,q,sign = r,b,q,z+k*q,-sign
    assert a==1 and q==N and pairs[-1][3]>=2
    return pairs


def composites():
    entries=overlaps=nontrivial=joint=0
    for N in [*range(3,139),144,180,210,240,256,360,420,512,720,840,1024,1155,2310]:
        for c in range(1,N):
            if gcd(c,N)!=1:
                continue
            data=euclid(N,c)
            entries+=len(data)
            if N<=210 or c<5:
                # No reciprocity or continued fractions in this value of 12s.
                direct = 3*sum((2*x-N)*(2*(x*c%N)-N) for x in range(1,N))
                alt = N*N*sum(e*k for _,_,e,k,_ in data)
                assert abs(direct-alt)<=5*N*N
                unsigned=sum(k for _,_,_,k,_ in data)
                M=max(k for _,_,_,k,_ in data)
                assert 0 <= N*N*unsigned-abs(alt) <= 2*N*N*(unsigned-M)
            for (q,r,e,_,u),(t,s,f,_,v) in combinations(data,2):
                det=abs(e*r*t-f*s*q)
                g=gcd(q,t,N)
                assert det and det%N==0
                h=det//N
                assert h==abs(q*v-t*u) and h%g==0
                A,B=sorted((r*t,s*q),reverse=True)
                assert A%(g*g)==B%(g*g)==0
                assert A>=B and 2*A>=h*N and A*B==r*q*s*t
                assert A+B==h*N or A-B==h*N
                if g>1:
                    nontrivial+=1
                # The two congruences have exactly g solutions before restricting to units.
                if N<=45 or (g>1 and N<=144):
                    assert sum((z*q-e*r)%N==0 and (z*t-f*s)%N==0
                               for z in range(N))==g
                    joint+=1
                overlaps+=1
    assert nontrivial>0
    print(f"{entries} digits, {overlaps} digit pairs, {nontrivial} with g>1, {joint} joint counts.")


def mu(d):
    sign=1
    for p in range(2,isqrt(d)+1):
        if d%p==0:
            d//=p
            sign=-sign
            if d%p==0:
                return 0
    return -sign if d>1 else sign


def triangle(X):
    for q in range(1,X+1):
        for r in range(1,X//q+1):
            yield r,q


def harmonic():
    # Möbius inversion and the Fourier identity, including rational endpoints.
    trials=0
    for X in (1,2,3,6,24,61,100):
        for h,m in ((0,1),(1,2),(1,3),(1,5),(3,8),(1,31),(13,61),(60,61)):
            def weight(r,q):
                a,b=(r*h)%m,(q*h)%m
                return min(a,m-a,b,m-b)
            direct=sum(Fraction(weight(r,q),m*r*q) for r,q in triangle(X) if gcd(r,q)==1)
            lifted=sum(Fraction(mu(d)*weight(r*d,q*d),m*r*q*d*d)
                       for d in range(1,isqrt(X)+1) for r,q in triangle(X//(d*d)))
            assert direct==lifted
            # Bound the tail from the absolute value of each omitted Fourier mode.
            J=240
            vals=[1-cos(2*pi*k/m) for k in range(m)]
            for r,q in triangle(min(X,20)):
                lhs=weight(r,q)/m
                rhs=fsum(vals[j*r*h%m]*vals[j*q*h%m]/(pi*j)**2 for j in range(1,J+1))
                assert -1e-13 <= lhs-rhs <= 4/(pi*pi*J)+1e-13
            for k in range(1,2*X+1):
                assert sum(mu(d) for d in range(1,k+1) if k%d==0)==int(k==1)
            trials+=1
    print("Harmonic weights, Fourier tails and Möbius inversion passed",trials,"cases.")


def intervals():
    cases=0
    for p in range(3,84,2):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        for c in range(1,p):
            data=euclid(p,c)
            # Scale K by p^2. Combine all interval lengths before taking absolute values.
            for weights in ([1]*p, [int(j==p//2) for j in range(p)], [(3*j+1)%5 for j in range(p)]):
                terms=[]
                for q,r,e,k,_ in data:
                    K=0
                    for b,w in enumerate(weights):
                        i,j=(b*r)%p,(e*b*q)%p
                        K+=w*(p*min(i,j)-i*j)
                    assert 0<=4*K<=p*p*sum(weights)
                    term=Fraction(e*K,p*q*r*sum(weights)) if 2*r*q<p else Fraction(0)
                    assert abs(term) <= k+2
                    terms.append(term)
                digits=[t[3] for t in data]
                loss=sum(map(abs,terms))-abs(sum(terms))
                assert 0 <= loss <= 2*(sum(digits)-max(digits)+2*len(data))
                cases+=1
    print("Checked absolute-value cancellation on",cases,"mixtures.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    composites()
    harmonic()
    intervals()
