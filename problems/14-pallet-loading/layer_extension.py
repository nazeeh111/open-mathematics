"""Grid and staircase certificates for TOPP 55, with no expansion.

verify uses the original five positive integers and the certificate.
After acceptance use certificate.tile(i) for 1 <= i <= n. The builder
stretch reads finite marked runs from one or more source panels.
It never searches for those panels. All arithmetic is integral.
"""

from bisect import bisect_left
from typing import NamedTuple


def _nat(x):
    return type(x) is int and x > 0


class Grid(NamedTuple):
    x: int
    y: int
    dx: int
    dy: int
    cols: int
    rows: int

    def size(self):
        return self.cols*self.dx, self.rows*self.dy, self.cols*self.rows

    def tile(self, i):
        if not _nat(i) or i > self.cols*self.rows:
            raise IndexError(i)
        row, col = divmod(i-1,self.cols)
        return self.x+col*self.dx, self.y+row*self.dy, self.dx, self.dy


class Stair(NamedTuple):
    """One tall grid per step, flanked by short grids on either side."""
    x: int
    y: int
    a: int
    b: int
    mu: int
    nu: int
    step: int
    gap: int
    copies: int

    def _blocks(self):
        middle = (self.step-self.gap)//self.b*self.mu
        wing = self.step//self.a*self.nu
        return middle,wing

    def size(self):
        m,u = self._blocks()
        k = self.copies
        return (k*self.step-self.gap, self.a*self.mu+(k-1)*self.b*self.nu,
                k*(m+(k-1)*u))

    def tile(self, i):
        if not _nat(i):
            raise IndexError(i)
        m,u = self._blocks()
        k,a,b = self.copies,self.a,self.b
        line, pos = divmod(i-1,m+(k-1)*u)
        if line >= k:
            raise IndexError(i)
        D = self.step
        x,y = self.x, self.y+line*b*self.nu
        if pos < line*u:
            wing = Grid(x,y+a*self.mu-b*self.nu,a,b,line*D//a,self.nu)
            return wing.tile(pos+1)
        pos -= line*u
        x += line*D
        if pos < m:
            return Grid(x,y,b,a,(D-self.gap)//b,self.mu).tile(pos+1)
        wing = Grid(x+D-self.gap,y,a,b,(k-1-line)*D//a,self.nu)
        return wing.tile(pos-m+1)


class Panel(NamedTuple):
    height: int
    copies: int
    boxes: tuple


class Certificate(NamedTuple):
    transpose: bool
    panels: tuple

    def tile(self, i):
        """Return the one-based tile on the original pallet after verification."""
        if not _nat(i):
            raise IndexError(i)
        pos, offset = i-1,0
        for h,c,boxes in self.panels:
            single = sum(g.size()[2] for g in boxes)
            if pos >= single*c:
                pos -= single*c
                offset += h*c
                continue
            copy, pos = divmod(pos,single)
            for g in boxes:
                count = g.size()[2]
                if pos < count:
                    x,y,w,t = g.tile(pos+1)
                    y += offset+copy*h
                    return (y,x,t,w) if self.transpose else (x,y,w,t)
                pos -= count
        raise IndexError(i)


def _shaped(g,a,b):
    if type(g) is Grid and len(g)==6:
        return (all(type(t) is int for t in g) and
                (g.dx,g.dy) in ((a,b),(b,a)) and min(g.cols,g.rows)>0)
    if type(g) is Stair and len(g)==9:
        if not all(type(t) is int for t in g) or (g.a,g.b) not in ((a,b),(b,a)):
            return False
        return (min(g.mu,g.nu,g.copies)>0 and
                g.b*g.nu < g.a*g.mu < 2*g.b*g.nu and
                g.step > g.gap > 0 and
                g.step%g.a == (g.step-g.gap)%g.b == 0)
    return False


def verify(A,B,a,b,n,certificate):
    """Check panel heights, local boxes, separation, multiplicity and total count."""
    if (not all(_nat(v) for v in (A,B,a,b,n))
            or type(certificate) is not Certificate or len(certificate)!=2):
        return False
    flip, panels = certificate
    if type(flip) is not bool or type(panels) is not tuple:
        return False
    W,H = (B,A) if flip else (A,B)
    used = total = 0
    for panel in panels:
        if type(panel) is not Panel or len(panel)!=3:
            return False
        h,c,boxes = panel
        if not _nat(h) or not _nat(c) or type(boxes) is not tuple or not boxes:
            return False
        used += h*c
        if used > H:
            return False
        prior = []
        for g in boxes:
            if not _shaped(g,a,b):
                return False
            width, height, count = g.size()
            x,y = g.x,g.y
            X,Y = x+width,y+height
            if not (0<=x<X<=W and 0<=y<Y<=h):
                return False
            for l,v,r,w in prior:
                if x<r and l<X and y<w and v<Y:
                    return False
            prior.append((x,y,X,Y))
            total += c*count
    return total==n


class Run(NamedTuple):
    """An occupied interval of a source band. Cuts are (layer,offset,j)."""
    band: int
    rank: int
    tall: bool
    left: tuple
    right: tuple


class Script(NamedTuple):
    """Primitive-panel multiplier, source period, seam and explicit source runs."""
    multiplicity: int
    period: int
    seam: int
    runs: tuple


def _ceil(x,y):
    return -(-x//y)


def _convert(plan, script, copies, regular):
    """Convert either a reciprocal seed or a panel in the residual regime."""
    from math import gcd
    W,H,a,b,d,e,m,v,Z,R,T,scale,flip,_ = plan
    q = _ceil(T,R)
    z = q*R-T
    step = a*b-d*R*Z
    c,M,s,runs = script
    if not all(_nat(value) for value in (c,M,s,copies)) or s>=M:
        raise ValueError("invalid source period, seam or multiplicity")
    # With regular=True the seed uses full-height groups and unscaled labels.
    if regular:
        mu,nu,fac = m,v,d
        period,rem,den = (q-1)//(R-z),0,1
    else:
        divisor = gcd(m,v)
        mu,nu,fac = m//divisor,v//divisor,1
        period,rem = divmod(Z,step)
        den = step
    r,C = d*R//fac,d*z//fac
    B = r-C
    added = period-M
    if added<0 or not 1<=q-B*period<=B:
        raise ValueError("target outside source range")
    high,low = a*mu,b*nu
    Hpanel = c*(R*high+T*low)

    def cut(label):
        ell,f,j = label
        K = _ceil(ell+f*rem//den-s,M)
        next_x = (ell+K*added)*step+(f*Z-j)*fac
        return K,next_x

    transformed = []
    marked = set()
    for rec in runs:
        k,P,tall,left,right = rec
        before,x = cut(left)
        after,X = cut(right)
        if X<x:
            raise ValueError("reversed run")
        if X==x:
            continue
        selected = bool(added and tall and before!=after)
        if selected:
            if (k in marked or after!=before+1 or left[2]!=0
                    or right!=(left[0]+1,left[1],r)):
                raise ValueError("invalid seam through tall run")
            marked.add(k)
        transformed.append((k,P,tall,x,X,selected))
    if added and len(marked)!=c*R*B:
        raise ValueError("wrong number of selected bands")
    positions = sorted(marked)
    boxes = []
    for k,P,tall,x,X,selected in transformed:
        K = k + added*bisect_left(positions,k)
        y = K*low + P*(high-low)
        if selected:
            if X-x!=(added+1)*step-d*R:
                raise ValueError("wrong staircase width")
            box=Stair(x*scale,y*scale,a*scale,b*scale,mu,nu,
                      step*scale,d*R*scale,added+1)
        else:
            if tall and k in marked:
                raise ValueError("unselected tall run in a split band")
            dx,dy,ny = (b,a,mu) if tall else (a,b,nu)
            nx,rem0 = divmod(X-x,dx)
            if rem0:
                raise ValueError("nonintegral run width")
            box=Grid(x*scale,y*scale,dx*scale,dy*scale,
                     nx,ny*(added+1 if k in marked else 1))
        boxes.append(box)
    return Panel(Hpanel*scale,copies,tuple(boxes))


def stretch(A,B,a,b,n,sources,*,regular=False):
    """Try a list of (Script, copies) on all recognized orders. No donor search.

    The default interprets primitive-stack labels with phases in units of 1.
    Set regular=True for the reciprocal translated-table construction.
    The returned positive certificate can be verified without these scripts.
    An inapplicable script need not imply any exclusion.
    """
    from crossing_times import _plans
    args=(A,B,a,b,n)
    if not all(_nat(i) for i in args) or type(regular) is not bool:
        raise ValueError("five positive integers and a Boolean expected")
    sources=tuple(sources)
    for plan,_ in _plans(*args):
        try:
            panels=tuple(_convert(plan,src,c,regular) for src,c in sources)
        except ValueError:
            continue
        ans=Certificate(plan.transpose,panels)
        if verify(*args,ans):
            return ans
    return None


def translated_seed(R,z,period,remainder,seam):
    """Explicitly enumerate a SMALL donor, never the target's long table.

    This convenience constructor takes time polynomial in the numerical
    size of the donor. It is separate from the bit-time verifier and reader.
    """
    from crossing_times import TranslatedTable
    D=R-z
    if not (0<z<R and 1<=remainder<=D and 1<=seam<period):
        raise ValueError("invalid parameters for reciprocal seed")
    q=D*period+remainder
    T=q*R-z
    table=TranslatedTable(R,T,1,period)

    def pair(i,j):
        if i==0 or j==0:
            return (0,0,0),(0,0,0)
        if i==R+1 or j==T+1:
            return (q+1,z,R),(q+1,z,R)
        x,P,Q,ell,f=table.cell(i,j)
        return (ell,f,Q+x),(ell,f,Q)

    out=[]
    for i in range(1,R+1):
        for j in range(T+1):
            left,right=pair(i,j)[1],pair(i,j+1)[0]
            if left!=right:
                out.append(Run(R-i+j,R-i,True,left,right))
    for i in range(R+1):
        for j in range(1,T+1):
            left,right=pair(i,j)[0],pair(i+1,j)[1]
            if left!=right:
                out.append(Run(R-i+j-1,R-i,False,left,right))
    return Script(1,period,seam,tuple(out))
