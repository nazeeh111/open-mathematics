"""Check the dual transform and common-cell correction by exact arithmetic.

The body pays one with probability t and zero otherwise. Add live credit
1-t. This is a test family of shorter laws. No optimality over laws is used.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
if not __debug__:
    raise SystemExit("enable assertions")

def primitive(i,j,t):
    # Integral of x^i (1-x)^j from zero to t.
    return sum((-1)**h*comb(j,h)*t**(i+h+1)/(i+h+1) for h in range(j+1))

def exercise(k,M,t):
    m=M-1
    N=k+M
    c=1-t
    u=c/t
    shorter=(N-1)*c+sum(min(k,i)*comb(N-1,i)*t**i*c**(N-1-i) for i in range(N))
    # Size-biased beta law for the transformed prophet. At x < t the
    # transformed finite layer is (M u - u^M (x/(1-x))^m)/m.
    density=N*comb(N-1,k)
    low=(M*u*primitive(k,m,t)-u**M*primitive(k+m,0,t))/m
    high=primitive(k-1,m+1,F(1))-primitive(k-1,m+1,t)
    longer=k+N*c-k*c+k*t*density*(low+high)
    assert longer==k+F(M,m)*(shorter-k)
    @lru_cache(None)
    def W(j,b):
        assert b<M
        if not j or not b:return F(0)
        # Bellman maximization of a piecewise affine function.
        return max(c+min(p,t)-p+p*W(j-1,b)+(1-p)*W(j,b-1) for p in (0,t,1))
    def H(j,b):
        if b==M or j==0:return F(0)
        if b==0:return F(1)
        return W(j,b)-W(j,b-1)
    def A(j,b):
        if b==M:return F(0)
        return W(j,b)-W(j-1,b)
    def V(j,b):
        if j==0 or b==0:return F(j)
        left=(M-b)*W(j,b) if b<M else F(0)
        return j+(left+b*W(j,b-1))/m
    def proposal(y):
        if y==M:return F(1,4),F(1)
        if M==2 and y==1:return F(1,4),F(1,3)
        if y<=F(2,3):return F(1,4),F(0)
        lo,hi=F(0),F(1)
        for _ in range(200):
            d=(lo+hi)/2
            w=M*d**m
            z=m*d**M
            if w>=y:hi=d
            elif z+1<=y:lo=d
            else:return (z+1-y)/(z+1-w),d
        raise ArithmeticError('inverse')
    records={}
    def visit(j,b,y,word):
        # Returns the reward of the longer policy, Z and the expected
        # sum of local residues (unscaled), conditional on this word.
        assert 0<=y<=M
        if not j:return F(0),F(0),F(0)
        if not b:return F(j),y,F(0)
        p,d=proposal(y)
        eta=1-p
        assert 0<p<1 and 0<=d<=1
        w=M*d**m
        f=m*d**M
        if d:assert p*w+eta*(1+f)==y
        else:assert y<eta
        if b==M:assert w==M and f==m
        z=eta/p
        r=min(1,u/z)
        transformed=c*z+t*(z*r**M+F(M,m)*u*(1-r**m))
        pay=p*(1+transformed)
        E=pay+p*V(j-1,b)+eta*V(j,b-1)-V(j,b)
        # Check the integrated two supporting lines and the current potential.
        assert m*p*transformed <= (p*(w*A(j,b-1)+(M-w)*A(j,b))+
            eta*(f*H(j,b-1)+(m-f)*H(j,b)))
        X=y-b
        S=w-b
        R=f-b+1
        after=p*S*H(j-1,b)+eta*R*H(j,b-1)
        first=after-(p*S+eta*R)*H(j,b)
        last=after-X*H(j,b)
        assert m*E<=first<=last
        records[word]=(y,m*E,first,last)
        l=visit(j-1,b+0,w,word+'S')
        h=visit(j,b-1,f,word+'R')
        v,g,e=[p*x+eta*q for x,q in zip(l,h)]
        assert pay+v==V(j,b)+E+e
        assert m*(E+e)<=g-X*H(j,b)
        return pay+v,g,E+e
    reward,cost,residual=visit(k,M,F(M),'')
    assert reward<=k+F(M,m)*W(k,m)+cost/m
    if k==M==2 and t==F(3,4):
        assert records['SR']==(1,F(1,18),F(1,12),F(1,12))
        assert records['RS']==(F(2,3),F(1,18),F(1,16),F(1,12))
    return len(records)

if __name__=='__main__':
    counts=[exercise(k,M,t) for t in (F(1,5),F(1,2),F(3,4),F(9,10))
            for k in range(1,6) for M in range(2,6)]
    print('Checked dual transfers on',len(counts),'trees and',sum(counts),'interior histories')
