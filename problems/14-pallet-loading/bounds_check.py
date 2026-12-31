"""Independent check of the orientation lower bound from full integer
matrices fitted without path averaging. This test uses the companion reader.
"""
from itertools import product
from collections import Counter
from math import gcd
from several_residues import Problem,forced_matrix,edges
from two_mixed import solve
from verify_two import least
if not __debug__:raise RuntimeError('enable assertions')
C=Counter()
def case(B,sig,S,u):
    T=[[u,S-u],[S-u,u]]
    P=B.a*B.b
    M,H,cap=forced_matrix(B,T)
    E=edges(2,B.a,B.U)
    path=[];x=B.left
    while x!=B.right:
        i=next(i for i,z in enumerate(E) if z[0]==x)
        path.append(i)
        x=E[i][1]
    ret=[i for i in range(3) if i not in path]
    r,d=len(path),2//len(path)
    w=sig*d*B.Z%B.b;h=sig*d*B.U%B.a
    lam2,rem=divmod(2*sum(M[i][j] for i,j in product(ret,repeat=2)),len(ret)**2)
    assert not rem and lam2>=0 and (lam2%2==0 if d==1 else (lam2-S)%2==0)
    m2=2*(S+2)//d
    g2,a0=divmod(2*B.X-m2*w,B.b)
    k2,b0=divmod(2*B.Y-m2*h,B.a)
    assert not a0 and not b0
    h2=r*(m2*w*h+g2*B.a*w+k2*B.b*h)
    assert 2*H==h2+lam2*P and g2+lam2>=0 and k2+lam2>=0
    if d==2:assert lam2>=abs(2*u-S)
    C['matrix identities']+=1;C['fractional averages']+=lam2%2
    C['negative paddings']+=min(g2,k2)<0
    if h2%2==0:
        test=min(g2,k2)>=0 and not (g2%2 or k2%2 or m2%2) and (d==1 or 2*u==S)
        verdict,A=solve(B.W,B.H,B.a,B.b,T,h2//2,(sig,sig))
        assert verdict==test and type(verdict)==bool
        C['equality decisions']+=1;C['equality attained']+=test
        if test:
            assert H==A.horizontal and lam2==0 and cap>=A.pad_x*A.pad_y
            for n in sorted({1,A.pad_x*A.pad_y//2,A.pad_x*A.pad_y}):
                if n>A.pad_x*A.pad_y:continue
                ok,Z=solve(B.W,B.H,B.a,B.b,T,H+n*P,(sig,sig))
                assert ok and Z.horizontal==H+n*P
                C['square choices']+=1

for a,b in product(range(3,13),repeat=2):
    if gcd(a,b)!=1:continue
    for sig,S in product((-1,1),range(1,min(a,b)-1)):
        W0=least(a,b,2*sig,-sig*S)
        H0=least(a,b,sig*S,-2*sig)
        for p,q in [(1,1),(1,2),(3,2)]:
            W,H=W0+p*a*b,H0+q*a*b
            B=Problem(W,H,a,b,2,2,1-sig,1+sig,1-sig,1+sig,W*H//(a*b))
            for u in range(S+1):case(B,sig,S,u)
print('PASS',dict(C))
