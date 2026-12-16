"""A decision at the remaining width for one family of band parameters.

Proof in the paper under 'A decision at the last width'. Coordinates are in
normalized units. Reconstruction queries need one binary search, regardless
of how many columns, rows or elementary tiles the array represents.
"""
from dataclasses import dataclass
from bands import Bands, signed_cases
from cyclic import Grid, bar_bound, normalized, representations


def _ceil(n,d):
    return (n+d-1)//d


def parameters(z):
    if type(z) is not Bands or not z.valid() or not 2<=z.R<z.T:
        raise ValueError("need valid bands with 2 <= R < T")
    p=z.a*z.b
    q=_ceil(z.T,z.R)
    gamma=p-z.N
    if z.R*(gamma+z.d)>=p:
        raise ValueError("a row increment needs more than one period")
    chi=_ceil(gamma,p-z.R*gamma)
    return q,q*z.R-z.T,gamma,chi


def threshold(z):
    """Width of the construction. The test has no height-uniqueness premise."""
    q,deficit,gamma,chi=parameters(z)
    if deficit!=1 or q<1+(z.R-1)*chi:
        raise ValueError("missing the split-table hypothesis")
    return z.base-(z.R+z.T-q-1)*z.a*z.b


def verify_layers(A,B,a,b,n,z,board=None):
    W,H,a,b,_=normalized(A,B,a,b,n)
    if board is not None:
        if (type(board) not in (list,tuple) or len(board)!=2
                or any(type(i) is not int or i<=0 for i in board)
                or board[0]>W or board[1]>H):
            return False
        W,H=board
    try:
        w=threshold(z)
    except ValueError:
        return False
    if z.transpose:
        W,H=H,W
    # Use exactly the prescribed width, with any surplus on its last runs.
    return ({a,b}=={z.a,z.b} and H==z.height and w<=W
            and (W-w)%(a*b)==0 and W*H-z.waste>=n*a*b)


def level_exclusion(W,z):
    """Use only after the height, vacancy and assignment tests of layers()."""
    try:
        q,z0,gamma,chi=parameters(z)
    except ValueError:
        return False
    p=z.a*z.b
    Z=p-z.a*pow(z.a,-1,z.b)
    r=z.d*z.R
    if r*(Z+1)>=p or gamma!=z.d*Z:
        return False
    width=z.base-(z.R+z.T-q-1)*p
    if W!=width:
        return False
    if q*z0<z.R:
        return True
    if z0==1 and z.d==1 and q<1+(z.R-1)*chi:
        return True
    # D_0 with the physical time, before any allowed coalescing.
    return (z.d*z0-r)*Z+(q-1)*(p-r*Z)<0


def layers(A,B,a,b,n):
    """Return Bands for the split construction, False for NO, else None.

    This supplements interlace(). It may leave inputs to that earlier test.
    """
    original=A,B,a,b,n
    W,H,a,b,_=normalized(*original)
    k=W*H-n*a*b
    flip=representations(H,a,b)>1
    if flip:
        W,H=H,W
    if (representations(H,a,b)>1 or
            not (0<k<min(a,b) or 0<k==bar_bound(W,H,a)==bar_bound(W,H,b))):
        raise ValueError("outside the one-dimension promise")
    undecided=False
    for z in signed_cases(W,H,a,b,k,flip):
        saved,rem=divmod(z.base-W,a*b)
        if rem or saved>z.ceiling or level_exclusion(W,z):
            continue
        if verify_layers(*original,z):
            return z
        undecided=True
    return None if undecided else False


def _total(R,offset,step,w):
    """Sum min(w,offset+i*step) over zero-based row numbers."""
    if w<=offset:
        return w*R
    small=min(R,_ceil(w-offset,step))
    return small*offset+step*small*(small-1)//2+(R-small)*w


def _left(R,q,offset,step,i,j):
    """Return preceding row sum, preceding column sum, entry, level."""
    low,high=1,q-1
    while low<high:
        mid=(low+high)//2
        if _total(R,offset,step,mid)>=j:
            high=mid
        else:
            low=mid+1
    w=low
    rank=j-_total(R,offset,step,w-1)
    # First participating row has s_i-1 >= w.
    first=1+max(0,_ceil(w-offset,step))
    target=first-1+rank
    pieces=offset+(i-1)*step
    P=R*(min(w-1,pieces)+int(first<=i<target))
    return P,R*int(i>target),R*int(i==target),min(w,pieces)


@dataclass(frozen=True)
class Layers:
    z: Bands
    W: int

    def __post_init__(self):
        if (type(self.W) is not int or self.W<threshold(self.z)
                or (self.W-threshold(self.z))%(self.z.a*self.z.b)):
            raise ValueError("wrong board width")

    def cell(self,i,j):
        z=self.z
        R,T=z.R,z.T
        if not 1<=i<=R or not 1<=j<=T:
            raise IndexError((i,j))
        q,_,_,step=parameters(z)
        left=_total(R,0,step,q-1)
        if j<=left:
            return _left(R,q,0,step,i,j)
        if j<left+R:
            k=j-left
            l=1+(i-1)*step
            P=(l-1)*R+((R-1) if k>i else (i-1 if k==i else 0))
            Q=0 if i<=k else (R-k if i==k+1 else R)
            c=R-k if i==k else (k if i==k+1 else 0)
            return P,Q,c,l
        P,Q,c,l=_left(R,q,q-1-(R-1)*step,step,R+1-i,T+1-j)
        return T-P-c,R-Q-c,c,q+1-l

    def meet(self,i,j):
        z=self.z
        P,Q,c,l=self.cell(i,j)
        p=z.a*z.b
        y=l*p-(P+Q+c)*(p-z.N)-z.d*Q
        return y-z.d*c,y

    def segment(self,kind,i,j):
        z=self.z
        if kind=="A" and 1<=i<=z.R and 0<=j<=z.T:
            x=0 if j==0 else self.meet(i,j)[1]
            end=self.W if j==z.T else self.meet(i,j+1)[0]
            y=(z.R-i)*z.M+j*z.C
            w,h,total=z.b,z.a,z.M
        elif kind=="B" and 0<=i<=z.R and 1<=j<=z.T:
            x=0 if i==0 else self.meet(i,j)[0]
            end=self.W if i==z.R else self.meet(i+1,j)[1]
            y=(z.R-i)*z.M+(j-1)*z.C
            w,h,total=z.a,z.b,z.C
        else:
            raise IndexError((kind,i,j))
        if not 0<=x<=end<=self.W or (end-x)%w:
            raise ArithmeticError("invalid split-array run")
        if x==end:
            return None
        if z.transpose:
            return Grid(y,x,h,w,total//h,(end-x)//w)
        return Grid(x,y,w,h,(end-x)//w,total//h)
