"""Indexed packings for complementary residues and positive inverse displacements.

Run beside diagonal_reader.py and diagonal_template.py or put their directory
on PYTHONPATH.  The geometric formulas here use the actual, ordered tile sides.
"""
from dataclasses import replace
from math import gcd
from diagonal_reader import Reader as SignedReader, Macro, limit, Optimum as BaseOptimum


def check_sides(a,b,t):
    if not 1<=t<min(a,b)-1 or gcd(a,b)!=1:
        raise ValueError("Outside the coprime residue range.")
    U=pow(b,-1,a)
    Z=(b*U-1)//a
    E,D=2*U-a,2*Z-b
    if not 0<t*E<a or not 0<t*D<b:
        raise ValueError("Displacements must be positive and smaller than the specified bounds.")
    return U,Z,E,D


def length_parameters(a,b,t,p,q):
    if min(p,q)<0:
        raise ValueError("Both walls must admit filling sums.")
    U,Z,E,D=check_sides(a,b,t)
    N,C=b*U,a*Z
    W=N+a*(t*Z%b)+a*b*p
    H=C+b*(t*U%a)+a*b*q
    assert W*H%(a*b)==t
    return W,H


def extensions(a,b,C,N,W0,H0,W,H):
    return [(x,y,u,z,w,h) for x,y,u,z,w,h in
            [(W0,0,W,C,b,a),(W0,C,W,H0,a,b),
             (0,H0,N,H,b,a),(N,H0,W,H,a,b)] if x<u and y<z]


class Lift(SignedReader):
    def __init__(self,a,b,t,p,q):
        U,Z,E,D=check_sides(a,b,t)
        W,H=length_parameters(a,b,t,p,q)
        # Read only the combinatorial template on a small formal tile pair.
        super().__init__(t+3-t%2,t,p,q)
        self.E,self.D,self.a,self.b=E,D,a,b
        self.U=(b*self.X+D*(t+1))//2
        self.V=(a*self.Y+E*(t+1))//2
        self.W0,self.H0=a*self.U+1,b*self.V-1
        self.W,self.H,self.n=W,H,W*H//(a*b)
        assert min(W-self.W0,H-self.H0)>=0
        assert (W-self.W0)%(a*b)==(H-self.H0)%(a*b)==0
        self.columns={}
        self.rows={}
        self.entries=[
            replace(o,
                    horizontal=(a+E*(1-2*o.h))*(b+D*(1-2*o.v))//4,
                    anchors=(b+D*(1-2*o.h))*(a+E*(1-2*o.v))//4)
            for o in self.entries]
        for o in self.entries:
            self.rows.setdefault(o.j,[]).append(o)
            self.columns.setdefault(o.i,[]).append(o)
        self._blocks={}
        self.nh=self.prefix(self.Y,'horizontal')
        self.nv=self.U*self.V-self.prefix(self.Y,'anchors')
        assert (self.nh+self.nv)*a*b+t==self.W0*self.H0
        self.extra=extensions(a,b,a*Z,b*U,self.W0,self.H0,W,H)
        assert self.n==self.nh+self.nv+sum((u-x)*(z-y)//(w*h) for x,y,u,z,w,h in self.extra)

    def macro(self,i,j):
        h,v,m=self.bits(i,j)
        if not m:
            return None
        k=self.signed_label(j,i,True)
        l=self.signed_label(i,j)
        assert 0<=k<=self.t and 0<=l<=self.t
        x=self.b*i+self.D*(k+h)
        y=self.a*j+self.E*(l+v)
        u=self.b*(i+1)+self.D*(k+1-h)
        z=self.a*(j+1)+self.E*(l+1-v)
        assert x%2==y%2==u%2==z%2==0
        return Macro(x//2,y//2,u//2,z//2,h,v)

    def near(self,s,transpose=False):
        # An endpoint may pass the nominal start of the next seam.
        step,n=(self.b,self.X) if transpose else (self.a,self.Y)
        j=2*s//step
        return range(max(0,j-2),min(n,j+1))


class Optimum(BaseOptimum):
    def __init__(self,a,b,t,p,q):
        U,Z,E,D=check_sides(a,b,t)
        self.W,self.H=length_parameters(a,b,t,p,q)
        self.P=a*b
        r,e=divmod(t,2)
        self.area=(not r or (min(p,q)>0 and r<=limit(p,q,e)))
        if self.area:
            self.reader=Lift(a,b,t,p,q)
            self.n=self.reader.n
            return
        self.n=self.W*self.H//self.P-1
        N,C,F=b*U,a*Z,b*E
        d,f=r*a*D,r*F
        W,H=N+d,C+f
        grids=[
            (0,0,C,f-F,a,b),
            (0,f-F,N,f-2,b,a),
            (N,0,W,f,a,b),
            (0,f-1,d,H,a,b),
            (d,f,W,H,b,a)]
        if e:
            grids.extend([(W,0,W+C,H+1,a,b),
                          (0,H,W-1,H+N,a,b),
                          (W-1,H+1,W+C,H+N,b,a)])
            W,H=W+C,H+N
        grids.extend(extensions(a,b,C,N,W,H,self.W,self.H))
        self.grids=[g for g in grids if g[0]<g[2] and g[1]<g[3]]
        assert all((u-x)%w==(z-y)%h==0 for x,y,u,z,w,h in self.grids)
        assert self.n*a*b==sum((u-x)*(z-y) for x,y,u,z,w,h in self.grids)


class Pallet:
    """Five integer input. Tile selection is zero based, in original units."""
    def __init__(self,A,B,a,b):
        if any(type(v)!=int or v<=0 for v in (A,B,a,b)):
            raise ValueError('Positive integral lengths required.')
        self.scale=g=gcd(a,b)
        for x,y in ((a//g,b//g),(b//g,a//g)):
            if min(x,y)<3:
                continue
            for self.swapped,W,H in [(False,A//g,B//g),(True,B//g,A//g)]:
                t=H%x
                if not (1<=t<min(x,y)-1 and W%x==1 and (W+t)%y==0 and (H+1)%y==0):
                    continue
                try:
                    w,h=length_parameters(x,y,t,0,0)
                except ValueError:
                    continue
                p,rx=divmod(W-w,x*y)
                q,ry=divmod(H-h,x*y)
                if min(p,q)<0 or rx or ry:
                    continue
                self.normalized=x,y,t,p,q
                self.layout=Optimum(x,y,t,p,q)
                self.capacity=self.layout.n
                return
        raise ValueError('No orientation meets all hypotheses.')

    def fits(self,n):
        if type(n)!=int or n<=0:
            raise ValueError('Positive count required.')
        return n<=self.capacity

    def tile(self,k):
        if type(k)!=int or not 0<=k<self.capacity:
            raise IndexError(k)
        x,y,w,h=self.layout.tile(k)
        if self.swapped:
            x,y,w,h=y,x,h,w
        return tuple(c*self.scale for c in (x,y,w,h))


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('A','B','a','b','n'):
        p.add_argument(key,type=int)
    p.add_argument('--index',type=int)
    args=p.parse_args()
    try:
        R=Pallet(args.A,args.B,args.a,args.b)
        fits=R.fits(args.n)
        print('optimum',R.capacity,'fits',fits)
        if args.index is not None:
            if not fits or not 0<=args.index<args.n:
                p.error("Index outside feasible request.")
            print('x y width height',*R.tile(args.index))
    except ValueError as error:
        p.error(str(error))
