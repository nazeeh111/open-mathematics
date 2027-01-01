"""Compute a nonlinear scalar evolution from two rational activation tables.
No deep trajectories. Truncated polynomials use (mean degree, difference degree).
"""
from fractions import Fraction as Q
from math import comb
import json,sys
class Ring:
    def __init__(self,order):self.order=order
    def add(self,*args):
        out={}
        for p in args:
            for k,x in p.items():out[k]=out.get(k,0)+x
        return {k:v for k,v in out.items() if v}
    def scale(self,p,q):return {k:x*q for k,x in p.items() if x*q}
    def mul(self,p,q):
        r={}
        for (x,y),a in p.items():
            for (u,v),b in q.items():
                k=(x+u,y+v)
                if sum(k)<=self.order:r[k]=r.get(k,0)+a*b
        return {k:v for k,v in r.items() if v}
    def powers(self,p):
        out=[{(0,0):Q(1)}]
        for _ in range(self.order):out.append(self.mul(out[-1],p))
        return out
    def compose(self,p,a,b):
        A=self.powers(a);B=self.powers(b)
        return self.add(*(self.scale(self.mul(A[i],B[j]),z) for (i,j),z in p.items()))
    def from_table(self,table,y):
        m=len(table)-1
        assert table[0]==0 and table[-1]<=1 and all(a<=b for a,b in zip(table,table[1:]))
        on=self.powers(y)
        off=self.powers(self.add({(0,0):Q(1)},self.scale(y,-1)))
        assert m<=self.order
        return self.add(*(self.scale(self.mul(on[i],off[m-i]),comb(m,i)*value) for i,value in enumerate(table)))

def make(m,powers):
    # Binomial expectation of (j choose s)/(m choose s) is y^s.
    assert max(powers)<=m
    return [sum(Q(comb(j,s),comb(m,s))*a for s,a in powers.items()) for j in range(m+1)]

def tables(which,lam=Q(1)):
    m=6 if which=='six' else 3
    def function(sign):
        if which=='quadratic':return {1:lam,2:-Q(1,5)}
        A={'cubic':Q(0),'three':Q(1,10),'six':Q(1,10),'jump':Q(11,100)}[which]
        f={1:lam,2:sign*A,3:-Q(1,5)}
        if m==6:f[6]=-Q(1,40)
        return f
    return [make(m,function(i)) for i in [1,-1]]

def reduce_tables(rho,plus,minus,order=7):
    assert 0<rho<1
    R=Ring(order)
    x={(1,0):Q(1)};u={(0,1):Q(1)}
    a,b=[R.from_table(tab,R.add(x,R.scale(u,s*rho))) for tab,s in [(plus,1),(minus,-1)]]
    f=R.scale(R.add(a,b),Q(1,2));h=R.scale(R.add(a,R.scale(b,-1)),Q(1,2))
    assert {k:v for k,v in f.items() if sum(k)<=1}==x
    assert {k:v for k,v in h.items() if sum(k)<=1}==R.scale(u,rho)
    # Scalar amplitude phi=x+terms vanishing at u=0. At each degree remove
    # transverse factors by inverting 1-rho^j on x^i u^j with j>0.
    phi=x;g=x
    def error():return R.add(R.compose(phi,f,h),R.scale(R.compose(g,phi,{}),-1))
    for n in range(2,order+1):
        e=error()
        assert all(sum(k)>=n for k in e)
        g=R.add(g,{(n,0):e.get((n,0),Q(0))})
        phi=R.add(phi,{(i,j):z/(1-rho**j) for (i,j),z in e.items() if i+j==n and j})
    assert not error()
    low=min((i for i,j in g if i>1),default=None)
    term=g[low,0] if low else None
    show=lambda p:[[i,j,str(v)] for (i,j),v in sorted(p.items())]
    return dict(degree=low,coefficient=str(term),decay=('1/'+str(low-1) if term and term<0 else None),
         tables=[[str(x) for x in t] for t in (plus,minus)],amplitude=show(phi),reduced=show(g),
         verified_order=order)

def main():
    if not __debug__:raise RuntimeError('assertions required')
    r=Q(10,11)
    sol={name:reduce_tables(r,*tables(name)) for name in ('quadratic','cubic','three','six','jump')}
    for name,t in sol.items():print(name,t['degree'],t['coefficient'],t['decay'],file=sys.stderr)
    print(json.dumps(dict(rho=str(r),gates=sol),indent=2))
if __name__=='__main__':main()
