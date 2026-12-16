"""Upper bounds from sampled lines and placements by balanced binary words.

On a normalized pallet the number of tiles is at most w*h for w=W//a,
h=H//a and a the shorter tile side. The routine near_grid is exact at
w*h, at w*h-1 under the two short-grid inequalities, and on the interval
proved in the paper. A None means unknown. No routine enumerates a word.
"""
from dataclasses import dataclass

from cyclic import Grid, bar_bound, normalized


@dataclass(frozen=True)
class Patch:
    """Lower left corner, size and a rational slope in the closed unit interval."""
    x: int
    y: int
    cols: int
    rows: int
    num: int
    den: int

    def flipped(self):
        # The complementary slope has the transposed box and count. It
        # need not give the literal reflection of individual positions.
        return Patch(self.y,self.x,self.rows,self.cols,self.den-self.num,self.den)

    def extent(self,a,b):
        """Safe width and height, even if the specified slope isn't reduced."""
        a,b = sorted((a,b))
        c = b-a
        h = (self.cols*self.num + self.den-1)//self.den
        v = (self.rows*(self.den-self.num) + self.den-1)//self.den
        return a*self.cols+c*h, a*self.rows+c*v

    def at(self,i,j,a,b):
        """Select a single normalized tile in the patch."""
        if not (0<=i<self.cols and 0<=j<self.rows):
            raise IndexError("outside the patch")
        a,b = sorted((a,b))
        def F(k):
            return self.num*k//self.den

        h = F(i+j)
        x = self.x+i*a+(b-a)*(h-F(j))
        y = self.y+j*a+(b-a)*(j-h+F(i))
        w,h = (b,a) if F(i+j+1)>h else (a,b)
        return Grid(x,y,w,h,1,1)


def verify_patches(A,B,a,b,n,patches):
    """Verify the whole certificate in its compressed form."""
    W,H,a,b,_ = normalized(A,B,a,b,n)
    if type(patches) not in (list,tuple):
        return False
    count = 0
    boxes = []
    for z in patches:
        if type(z) is not Patch:
            return False
        if (not all(type(i) is int for i in (z.x,z.y,z.cols,z.rows,z.num,z.den))
                or min(z.cols,z.rows,z.den)<=0 or not 0<=z.num<=z.den):
            return False
        w,h = z.extent(a,b)
        r,t = z.x+w,z.y+h
        if not (0<=z.x<r<=W and 0<=z.y<t<=H):
            return False
        for left,bottom,right,top in boxes:
            if max(left,z.x)<min(right,r) and max(bottom,z.y)<min(top,t):
                return False
        boxes.append((z.x,z.y,r,t))
        count += z.cols*z.rows
    return count>=n


def _frame(W,H,a,b,w,h,x,y):
    """Four arms around one omitted position, in directed axis order."""
    u,v = w-1,h-1
    if not (0<x<u and y<v<=2*y and v*b<=H):
        return None
    if u<=2*x:
        if u*b>W:
            return None
        i,j = u//2,v//2
        r = (u-i)*b
        right = Patch(W-r,0,u-i,j+1,1,1)
    else:
        if x*v+y*u-u*v < u-2*x:
            return None
        i,j = x,y
        r = (u-i)*a+i*(b-a)
        right = Patch(W-r,0,u-i,j+1,i,u-i)
    return (Patch(0,0,i+1,j,0,1),right,
            Patch(i*b,H-(v-j)*b,u-i+1,v-j,0,1),
            Patch(0,j*b,i,v-j+1,1,1))


def _layers(W,H,a,b,w,h,x,y):
    """Complete rows followed by a homogeneous horizontal block."""
    if w<=x:
        return (Patch(0,0,w,h,1,1),)
    r = min(h,w*y//(w-x))
    out = []
    if r:
        out.append(Patch(0,0,w,r,x,w))
    if r<h and W>=b:
        out.append(Patch(0,H-(h-r)*a,W//b,h-r,1,1))
    return tuple(out)


def near_grid(A,B,a,b,n):
    """Return a tuple of patches, False if proved impossible, else None."""
    original = A,B,a,b,n
    W,H,a,b,_ = normalized(*original)
    a,b = sorted((a,b))
    w,rho = divmod(W,a)
    h,sigma = divmod(H,a)
    q = w*h-n
    if q<0:
        return False
    if a==b:
        return (Patch(0,0,w,h,1,1),)
    x,y = rho//(b-a),sigma//(b-a)
    if x*h+y*w>=w*h:
        return (Patch(0,0,w,h,min(w,x),w),)
    if q==0:
        return False
    if q<min(w,h):
        u,v = w-q,h-q
        S = x*v+y*u-u*v
        if (S<0 or (S<v-y and S<q*(u-2*x))
                or (S<u-x and S<q*(v-2*y))
                or (S<min(v-y,u-x) and n>x*(h+q)+y*(w+q))):
            return False
    U = max(w-1-x,h-1-y)
    if U>0:
        P,Q = w*U+x,h*U+y
        if n*U*(U+1)>P*Q-bar_bound(P,Q,U):
            return False
    for flip in (False,True):
        layers = _layers(W,H,a,b,w,h,x,y)
        layouts = [layers]
        if q>=1 and min(w,h)>=2:
            layouts.append(_frame(W,H,a,b,w,h,x,y))
        for result in layouts:
            if result and sum(z.cols*z.rows for z in result)>=n:
                if flip:
                    result = tuple(z.flipped() for z in result)
                if not verify_patches(*original,result):
                    raise ArithmeticError("invalid balanced array")
                return result
        W,H,w,h,x,y = H,W,h,w,y,x
    return None
