"""Indexed dense packings for reciprocal modular steps (dense-checkerboards.tex).

Use beside diagonal_packets.py.  O(1) arithmetic families, binary parameters,
no expansion during construction or tile selection.
"""
from diagonal_packets import Packet, Board
from dense_sums import Sheet,at,const,sub,plus,first,range_intervals,moments


class Axis:
    def __init__(self,k,M,L,c,other):
        self.k,self.r,self.M,self.L,self.c=k,k-1,M,L,c
        self.mod=k*L-c
        self.w=L+(k-2)*self.mod
        self.d,self.n,self.other=k*M-1,2*k*M-1,k*other-1
        d=self.d
        self.size=2*self.w+self.n*self.r*L+c*(2*d*self.other+self.other-d+2*M)

    def start(self,i):
        # i is a column or row of the core.
        u=i//2
        return (self.w+i*self.r*self.L+
                (2*self.other*((i+1)//2)-u+(u+1)//self.k+
                 ((i+1)//2+self.k-1)//self.k)*self.c)

    def high(self,i):
        # First coordinate after the bounding interval for row or column i.
        return self.start(i)+self.r*self.L+self.c*(self.other if not i%2 else -1)

    def active(self,s):
        return first(self.n,lambda i:self.high(i)>s)

    def edges(self,i,j):
        # Position in axial rank i against transverse rank j.
        lo=self.start(i)+(-1)**i*((j+1)//2)*self.c
        return lo,lo+self.r*self.L-((i+j)%2)*self.c


class Dense:
    def __init__(self,k,M,N,L,H,c=1,d=1):
        if any(type(v)!=int or v<=0 for v in (k,M,N,L,H,c,d)) or k<3:
            raise ValueError("Expected positive integers and k at least three.")
        self.k,self.r,self.M,self.N=k,k-1,M,N
        self.x,self.y=Axis(k,M,L,c,N),Axis(k,N,H,d,M)
        self.ell,self.h,self.c,self.d=L,H,c,d
        self.m=2*k*k*M*N-k*(M+N)+1
        self.t=k*self.m+2
        self.p=2*(k-1)*(M+1)-3
        self.q=2*(k-1)*(N+1)-3
        self.s=L*d-H*c
        self.eta=self.theta=self.s
        self.b,self.a=k*L-c,k*H-d
        if abs(self.s)!=1 or self.t>=min(self.a,self.b)-1 or self.t*c>=self.b or self.t*d>=self.a:
            raise ValueError("Bad determinant, displacement or residue range.")
        self.X,self.Y=self.x.size,self.y.size
        self.W=self.a*self.X+self.s
        self.H=self.b*self.Y-self.s
        self.B=Board(self.W,self.H,self.a,self.b)
        self.n=self.B.N
        if (self.B.p,self.B.q,self.B.t,self.B.small)!=(self.p,self.q,self.t,self.s):
            raise ArithmeticError("Wall check")
        assert self.t*L//self.b==self.t*H//self.a==self.m
        self.areas=[self.r**2*L*H,(self.a-H)*(self.b-L)]
        self.ncore=sum(self.areas)*self.m-self.areas[1]
        self.sheets=[]
        for axis in range(2):
            for turn in range(2):
                self.sheets.extend(self.wall_sheets(axis,turn))
        self.nwall=sum(s.capacity for s in self.sheets)
        self.nvertical=self.below(self.Y)
        if self.ncore+self.nwall+self.nvertical!=self.n:
            raise ArithmeticError("Count check")

    def core(self,i,j):
        sign=self.s*(-1)**(i+j)
        return Packet(self.x.edges(i,j)[0],self.y.edges(j,i)[0],
                      sign,sign,self.r if (i+j)%2==0 else 1)

    def wall_sheets(self,axis,turn):
        A,B=(self.y,self.x) if axis else (self.x,self.y)
        k,r=self.k,self.r
        L,H=A.L,B.L
        c,d=A.c,B.c
        b,a=A.mod,B.mod
        w=A.w

        def family(kind):
            # kind 0 is the positive run before phase i=1...r-1,
            # kind 1 the negative run there, kind 2 the backward single sweep,
            # and kind 3 the resetting row (omitted on the final batch).
            G=B.M-int(kind==3)
            I=[r-1,r-1,r,1][kind]
            def run(g,j):
                i=[j+1,j+1,r,k][kind]
                y=B.start(2*(g*k+i)-1)
                x0=g*k*c
                if kind==0:
                    return x0+j*k*L+L,y-H,x0+w+j*c,y
                if kind==1:
                    return x0+i*k*L,y,x0+w+i*c,y+r*H-d
                if kind==2:
                    x=x0+(r-1-j)*k*L
                    return x,y+j*H,x+L,y+(j+1)*H
                return x0+k*c,y,x0+w+k*c,y+r*H-d
            zero=run(0,0)
            nextg=run(1,0) if G>1 else zero
            nextj=run(0,1) if I>1 else zero
            x,y,u,z=((a,b-a,c-a) for a,b,c in zip(zero,nextg,nextj))
            for i,j in [(G-1,I-1),(0,I-1),(G-1,0)]:
                assert tuple(at(v,i,j) for v in (x,y,u,z))==run(i,j)
            if axis:x,y,u,z=y,x,z,u
            if turn:
                x,y,u,z=sub(const(self.X),u),sub(const(self.Y),z),sub(const(self.X),x),sub(const(self.Y),y)
            pairs=[(r-1,0,-1),(r-2,0,-1),const(0),const(r-1)][kind]
            extra=int(kind!=0)
            def packet(g,j,index):
                l,t,_,_=run(g,j)
                l+=index//2*b+index%2*L
                sx,sy=(-1)**index,(-1)**kind
                if axis:
                    l,t,sx,sy=t,l,sy,sx
                if turn:
                    l=self.X-l-(self.ell if sx>0 else self.b-self.ell)
                    t=self.Y-t-(self.h if sy>0 else self.a-self.h)
                return Packet(l,t,sx*self.s,sy*self.s)
            def boxat(g,j,index):return self.B.panel(packet(g,j,index))
            v0=boxat(0,0,0).count
            v1=boxat(0,0,1).count if pairs[0] else 0
            sheet=Sheet(G,I,x,y,u,z,pairs,extra,(v0,v1),boxat,axis)
            sheet.packet=packet
            return sheet
        for kind in range(3+int(B.M>1)):
            yield family(kind)

    def boxes(self):
        """Expansion for bounded audits only."""
        for j in range(self.y.n):
            for i in range(self.x.n):yield self.core(i,j)
        for sheet in self.sheets:
            for g in range(sheet.G):
                for j in range(sheet.I):
                    for i in range(at(sheet.panels,g,j)):yield sheet.packet(g,j,i)

    def core_slice(self,s,r=None,flip=False,phase=False):
        # For a cut after s, count area below it if r is omitted.
        # Otherwise count covered unit cells in row s before r, or the
        # horizontal sign changes before a known free anchor there.
        X,Y=(self.y,self.x) if flip else (self.x,self.y)
        j=Y.active(s)
        area=(r is None)
        if area:
            A,B=self.areas
            n=j*X.n
            result=(n//2)*(A+B)+(n%2)*A
            i=X.n
        else:
            result=0
            i=X.active(r)
        if j==Y.n:return result
        for e in range(2):
            count=(i+1-e)//2
            lo,hi=Y.edges(j,e)
            step=(-1)**j*Y.c
            width=X.r*X.L-X.c*((j+e)%2)
            if area:
                for y,sign in ((lo,1),(hi,-1)):
                    n,h,_=moments(*range_intervals(count,y,step,s))
                    result+=sign*width*(n*(s-y)-h*step)
            else:
                for y,sign in ((lo,1),(hi,-1)):
                    l,u=range_intervals(count,y,step,s+1)
                    result+=sign*(u-l)*(1 if phase else width)
        if i<X.n:
            lo,hi=Y.edges(j,i)
            if lo<=s<hi:
                x,u=X.edges(i,j)
                result+=int(u<=r) if phase else min(u-x,max(0,r-x))
        return result

    def below(self,s):
        return self.X*s-self.core_slice(s)-sum(o.below(s) for o in self.sheets)

    def before(self,r,s,flip=False,phase=False):
        occ=self.core_slice(s,r,flip,phase)+sum(o.before(r,s,flip,phase) for o in self.sheets)
        return occ%2 if phase else r-occ

    def tile(self,index):
        """Zero-based tile in physical coordinates, x,y,width,height."""
        if type(index)!=int or not 0<=index<self.n:
            raise IndexError(index)
        if index<self.ncore:
            q,index=divmod(index,sum(self.areas))
            e=int(index>=self.areas[0])
            j,i=divmod(2*q+e,self.x.n)
            return self.B.panel(self.core(i,j)).tile(index-e*self.areas[0])
        index-=self.ncore
        for sheet in self.sheets:
            if index<sheet.capacity:return sheet.tile(index)
            index-=sheet.capacity
        s=first(self.Y,lambda s:self.below(s+1)>index)
        index-=self.below(s)
        r=first(self.X,lambda r:self.before(r+1,s)>index)
        f=self.before(r,s,False,True)
        g=self.before(s,r,True,True)
        return self.a*r+self.s*f,self.b*s-self.s*g,self.a,self.b


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('k','M','N','L','H','c','d'):
        parser.add_argument(name,type=int)
    parser.add_argument('--index',type=int)
    args=parser.parse_args()
    C=Dense(args.k,args.M,args.N,args.L,args.H,args.c,args.d)
    print('pallet',C.W,C.H,'tile',C.a,C.b,'capacity',C.n,'vacancies',C.t)
    if args.index is not None:print(*C.tile(args.index))
