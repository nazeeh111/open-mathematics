"""Sharp activity ceilings. Independent exact path sums on explicit graphs and
outward arithmetic for the recursively defined larger examples. No dependencies.
"""
from decimal import Decimal,localcontext
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
from math import isqrt
import json,sys

class Graph:
    def __init__(self):
        self.g=[]
    def v(self):
        self.g.append(set())
        return len(self.g)-1
    def edge(self,i,j):
        assert i!=j and j not in self.g[i]
        self.g[i].add(j);self.g[j].add(i)
    def chain(self,*ids):
        for a,b in zip(ids,ids[1:]):self.edge(a,b)
    def hexagons(self,h):
        # Vertices are appended in outer cycle order.
        u=self.v()
        if h:
            l,r,a=self.hexagons(h-1)
            s,t,_=self.hexagons(h-1)
            v=self.v()
            self.edge(u,l);self.edge(r,s);self.edge(t,v)
        else:
            a,b,c,d,v=[self.v() for _ in range(5)]
            self.chain(u,a,b,c,d,v)
        self.edge(v,u)
        return u,v,a
    def face(self,h):
        # Four children face the common rung. The right child in each pair is reflected.
        l,r,a=self.hexagons(h)
        s,t,b=self.hexagons(h)
        self.edge(r,s)
        return l,t,a,s+t-b
    def construct(self,i,h):
        if i<2:
            self.marks=self.hexagons(h)
        elif i==2:
            u=self.v();l,r,b,c=self.face(h)
            v=self.v();s,t,d,a=self.face(h)
            self.edge(u,v);self.edge(u,l);self.edge(u,t)
            self.edge(r,v);self.edge(s,v)
            self.marks=a,b,c,d
        else:
            v=self.v();s=self.v();t=self.v();a,b,_=self.hexagons(h);u=self.v()
            self.chain(v,s,t,a);self.chain(b,u,v)
            self.marks=v,s,t,u
        n=len(self.g)
        assert all((k+1)%n in es and 2<=len(es)<=3 for k,es in enumerate(self.g))
        assert all(len(self.g[k])==2 for k in self.marks)
        chords=[(a,b) for a,es in enumerate(self.g) for b in es if a+1<b and b-a<n-1]
        assert not any(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(chords,2))
        # Each bounded face is a hexagon, check by deleting ears of the chord diagram.
        for a,b in [(-1,n),*chords]:
            length=(n if a<0 else b-a+1)
            inside=[(l,r) for l,r in chords if a<l<r<b]
            for l,r in inside:
                if not any(i<l<r<j for i,j in inside):length-=r-l-1
            assert length==6
        return self
    def Z(self,x,a,b,delete=None):
        # One pair for each open segment between two edges in the frontier.
        # Two external half-edges are distinguished by negative integer tokens.
        # No recursion on faces is used. Closing a circle is forbidden.
        p,q=x.numerator,x.denominator
        dp={():1}
        for v,es in enumerate(self.g):
            up=sorted(j for j in es if j>v)
            ds=defaultdict(int)
            for key,val in dp.items():
                tails=[];left=[]
                for k,j in key:
                    if k==v or j==v:
                        if k==j:break
                        tails.append(j if k==v else k)
                    else:left.append((k,j))
                else:
                    if v in (a,b):tails.append(-1 if v==a else -2)
                    if not tails:ds[key]+=val*q
                    if v==delete or len(tails)>2:continue
                    for end in combinations(up,2-len(tails)):
                        k,j=sorted(tails+list(end))
                        nextkey=tuple(sorted(left+[(k,j)]))
                        ds[nextkey]+=val*(p if v!=a else q)
            dp=ds
        assert dp.keys()=={((-2,-1),)}
        return F(dp[((-2,-1),)],q**len(self.g))

def direct(i,h,x):
    G=Graph().construct(i,h)
    if i<2:
        u,v,a=G.marks
        Z=G.Z(x,u,v)
        test=Z*G.Z(x,u,a)/G.Z(x,v,a) if i==0 else Z
    elif i==2:
        a,b,c,d=G.marks
        test=G.Z(x,a,c)*G.Z(x,b,d)/(G.Z(x,a,d)*G.Z(x,b,c))
    else:
        v,s,t,u=G.marks
        test=(G.Z(x,s,u,v)/G.Z(x,s,u))/(G.Z(x,s,t,v)/G.Z(x,s,t))
    return len(G.g),test

def theory(i,h,x):
    Z,U,V=x+x**5,x+x**5,x**4+x**2
    for _ in range(h):
        P,Q=x*U,x*x*Z*V
        Z,U,V=x+x**3*Z**2,P+x*Q,Q+x*P
    if i==0:return Z*U/V
    if i==1:return Z
    if i==2:
        P,Q=x*U,x*x*Z*V
        return ((2*P*Q+x*(P*P+Q*Q))/(x*V*V+P*P*(x+x**3*Z**2)))**2
    K=x*x*Z
    return K*(1+x*K)/(K+x)

scale=10**72
class I:
    """Outward fixed-point intervals. Products and divisions are used only on nonnegatives."""
    __slots__=('l','r')
    def __init__(self,l,r):
        self.l=l;self.r=r
        assert l<=r
    @classmethod
    def val(cls,s):
        x=F(s)*scale
        return cls(x.numerator//x.denominator,-((-x.numerator)//x.denominator))
    def __add__(s,t):return I(s.l+t.l,s.r+t.r)
    def __sub__(s,t):return I(s.l-t.r,s.r-t.l)
    def __mul__(s,t):
        assert min(s.l,t.l)>=0
        return I(s.l*t.l//scale,-((-s.r*t.r)//scale))
    def __truediv__(s,t):
        assert s.l>=0 and t.l>0
        return I(s.l*scale//t.r,-((-s.r*scale)//t.l))
    def sqrt(s):
        a=isqrt(s.l*scale);b=isqrt(s.r*scale)
        return I(a,b+int(b*b<s.r*scale))
    def sign(s):
        assert s.l>0 or s.r<0,(s.l,s.r)
        return 1 if s.l>0 else -1
one=I.val(1);two=I.val(2)
def root_test(i,x):
    q=x*x
    if i==0:return (q+q+q+q*q*q-one-two*q*q).sign()
    if i==1:return (x+x*q-one).sign()
    if i==3:return (q+q-one).sign()
    y=(q+q)/(one+(one-(q+q)*(q+q)).sqrt())
    v=one-x*y
    return (y*v+q*y*y*y-v*v-y*y*v).sign()
def decimal(r):
    with localcontext() as c:
        c.prec=23
        return str(Decimal(r.numerator)/r.denominator)
def bracket(i):
    D=10**20
    a,b=[(65,66),(68,69),(685,686),(707,708)][i]
    lo,hi=(v*D//(100 if i<2 else 1000) for v in (a,b))
    def s(j):return root_test(i,I.val(F(j,D)))
    assert s(lo)<0<s(hi)
    while hi-lo>1:
        m=(hi+lo)//2
        if s(m)>0:hi=m
        else:lo=m
    return [decimal(F(j,D)) for j in (lo,hi)]
def depth(i,x,n=250):
    z=x+x*x*x*x*x
    w=(x*x+x*x*x*x)/z
    for h in range(n+1):
        D=x*x*z/w
        # The crossing witness fails iff x^4 z^2 > (1-D)^2.
        r=[z-w,z-one,x*x*z-(one-D),x*x*z-one][i]
        if i==2:assert D.r<scale
        if r.sign()>0:return h,[str(r.l),str(r.r)]
        w,z=(x+x*z*w)/(one+x*x*z*w),x+x*x*x*z*z
    return None,None
def vertices(i,h):
    m=2**(h+3)-2
    return [m,m,4*m+2,m+4][i]
def main():
    data={}
    ref=one/(two+two.sqrt()).sqrt()
    for i,(name,a,b) in enumerate(zip(('three','two','four','deletion'),('.66','.69','.70','.75'),('.65587','.68233','.68546','.708'))):
        u={'root':bracket(i),'x':a,'near_x':b,'direct':[]}
        assert depth(i,ref)==(None,None)
        for key,weight in (('',a),('near_',b)):
            h,interval=depth(i,I.val(weight))
            u[key+'height']=h
            u[key+'sign_integer_range']=interval
            u[key+'vertices']=vertices(i,h)
        for h in (u['height']-1,u['height']):
            N,test=direct(i,h,F(a))
            assert vertices(i,h)==N
            assert theory(i,h,F(a))==test
            assert (test>1)==(h==u['height']) and test!=1
            u['direct'].append(dict(height=h,vertices=N,ratio=decimal(test)))
        data[name]=u
    print(json.dumps(dict(scale=str(scale),reference_max_height=250,tests=data),indent=2))
if __name__=='__main__':main()
