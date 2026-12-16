"""A one-tile interval with exact tests on part of the short-side grid range.

These are binary arithmetic procedures. Generating one queried region never
requires iterating over preceding regions. A patch uses slots.Patch indexing.
"""
from dataclasses import dataclass, replace
from cyclic import normalized
from slots import Patch, near_grid, verify_patches


@dataclass(frozen=True)
class Shape:
    a: int
    b: int
    w: int
    h: int
    x: int
    y: int
    transpose: bool=False

    @property
    def P(self):
        return self.w-self.x

    @property
    def Q(self):
        return self.h-self.y

    @property
    def lower(self):
        return (self.w-1)*self.h+self.y+self.x*self.y//self.P

    @property
    def q(self):
        return self.w*self.h-self.lower-1

    @property
    def t(self):
        return self.Q-self.q

    @property
    def d(self):
        return self.P*self.t-self.x*self.y

    @property
    def width(self):
        return max(self.w*self.a+self.x*(self.b-self.a),(self.w-1)*self.b)

    @property
    def height(self):
        return self.h*self.a+self.y*(self.b-self.a)

    def choice(self):
        """False for NO at N0+1, None if open, a region count for YES."""
        P,Q,q,t,d,x,y=self.P,self.Q,self.q,self.t,self.d,self.x,self.y
        if not q or d>t or d>q*y:
            return False
        k,s=divmod(x,P-1)
        if d<=k*y:
            return (d+y-1)//y
        if t-d>=P-1-s:
            return k
        if (P>Q and y<=P-1) or (P==Q and x<=P-1):
            return False
        return None


def shape(W,H,a,b):
    """Test the domain in normalized units, with either order of a,b."""
    a,b=sorted((a,b))
    if a==b:
        return None
    w,rho=divmod(W,a)
    h,sigma=divmod(H,a)
    x,y=rho//(b-a),sigma//(b-a)
    if ((w-1)*b>W or (h-1)*b>H or x*h+y*w>=w*h):
        return None
    if (w-x,x)<(h-y,y):
        return Shape(a,b,h,w,y,x,True)
    return Shape(a,b,w,h,x,y)


@dataclass(frozen=True)
class Staggered:
    """A canonical plan. The final region has index count-1."""
    data: Shape
    count: int

    def region(self,i):
        if type(i) is not int or not 0<=i<self.count:
            raise IndexError(i)
        z=self.data
        a,b,P,y=z.a,z.b,z.P,z.y
        c=b-a
        delta=max(0,a-(P-1)*c)
        L=i*(P-1)*b
        u=i*(y+1)
        last=i==self.count-1
        X=z.x-i*(P-1) if last else 0
        D=P-1+X
        r=y
        if last:
            r+=z.t-i*y+int(z.d>i*y)
        parts=[]
        if u:
            parts.append(Patch(L+delta,0,D,u,1,1))
        if last:
            nmid=(P+X)*r-int(z.d>i*y)
            # Keeping (w-1)b matters if a<(P-1)c, which forces i=0.
            box=(z.width-L,r*a+y*c,a,b,nmid)
            middle=near_grid(*box)
            if not middle or not verify_patches(*box,middle):
                raise ArithmeticError("last middle rectangle")
            parts.extend(replace(p,x=L+p.x,y=u*a+p.y) for p in middle)
        else:
            parts.append(Patch(L,u*a,P,y,0,1))
        if u+r<z.h:
            parts.append(Patch(L,(u+r)*a+y*c,D,z.h-u-r,1,1))
        if z.transpose:
            return tuple(p.flipped() for p in parts)
        return tuple(parts)


def stagger(A,B,a,b,n):
    """Return patches, an indexed plan, False for NO, or None if undecided."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    z=shape(W,H,a,b)
    if z is None:
        return None
    if n<=z.lower:
        r=z.h-z.q-1
        bottom=([Patch(0,0,z.w,r,z.x,z.w)] if r else [])
        top=([Patch(0,z.height-(z.h-r)*z.a,z.w-1,z.h-r,1,1)]
             if r<z.h and z.w>1 else [])
        return tuple(p.flipped() if z.transpose else p for p in bottom+top)
    if n>z.lower+1:
        return False
    l=z.choice()
    if l is False or l is None:
        return l
    return Staggered(z,l+1)


def verify_stagger(A,B,a,b,n,plan,board=None):
    """Check an implicit schedule on a contained normalized board."""
    W,H,a,b,_=normalized(A,B,a,b,n)
    if type(plan) is tuple:
        return verify_patches(A,B,a,b,n,plan)
    if type(plan) is not Staggered or type(plan.data) is not Shape:
        return False
    if board is not None:
        if (type(board) not in (list,tuple) or len(board)!=2
                or any(type(k) is not int or k<=0 for k in board)
                or board[0]>W or board[1]>H):
            return False
        W,H=board
    z=plan.data
    if (type(plan.count) is not int or type(z.transpose) is not bool
            or not all(type(k) is int for k in (z.a,z.b,z.w,z.h,z.x,z.y))
            or shape(W,H,a,b)!=z or z.lower+1<n):
        return False
    l=z.choice()
    return type(l) is int and plan.count==l+1
