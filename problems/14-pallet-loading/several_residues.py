"""Short certificate reader for Several vacancy residues in pallet loading.

All inputs are integers in the reduced, ordered units of the paper. The reader
does not search for a layout. No loop in the reader depends on the number of
copies in a packet, the number of permitted labels, or the number of tiles.
"""

from bisect import bisect_left, bisect_right, insort
from dataclasses import dataclass
from math import gcd


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _integer(*values):
    _require(all(type(x) is int for x in values), 'integer field required')


def floors(n, modulus, step, start):
    """Sum floor((step*j+start)/modulus) on 0 <= j < n."""
    total = 0
    while True:
        q, step = divmod(step, modulus)
        total += q*n*(n-1)//2
        q, start = divmod(start, modulus)
        total += q*n
        n, start = divmod(step*n+start, modulus)
        if not n:
            return total
        modulus, step = step, modulus


def successor(span, modulus, step, source, target):
    """Clockwise successor among the retained multiples for labels 0..span."""
    if not 0 <= source <= span or not 0 <= target <= span or source == target:
        return False
    dist = (target-source)*step % modulus
    anchor = -step*source
    return floors(span+1, modulus, step, anchor)-floors(span+1, modulus, step, anchor-dist) == 1


def signed(source, target, j):
    """Signed unit-interval indicator between two labels."""
    return int(source <= j < target)-int(target <= j < source)


def filling_periods(width, a, b):
    """Number of representations minus one, or -1 if there is no filling sum."""
    return (width-b*((width*pow(b, -1, a)) % a))//(a*b)


@dataclass(frozen=True)
class Box:
    x: int
    y: int
    left: int
    right: int
    bottom: int
    top: int
    copies: int = 1


@dataclass(frozen=True)
class Problem:
    W: int
    H: int
    a: int
    b: int
    G: int
    J: int
    left: int
    right: int
    bottom: int
    top: int
    n: int

    @classmethod
    def tight(cls, W, H, a, b):
        """Strict equality at both moduli. Use unit residues or larger corners."""
        _integer(W, H, a, b)
        _require(min(W,H) > 0 and min(a,b) >= 2 and gcd(a,b) == 1, 'reduced dimensions')
        n, waste = divmod(W*H, a*b)
        _require(n > 0 and waste > 0, 'positive target and waste')
        def corner(d):
            u, v = W % d, H % d
            high, low = u*v, (d-u)*(d-v)
            _require(high != low and min(high,low) == waste, 'two strict minimizing products')
            return (u,v,1) if high < low else (d-u,d-v,-1)
        G, _, sigma = corner(a)
        _, J, tau = corner(b)
        L, B = (0 if sigma == 1 else G), (J if tau == 1 else 0)
        return cls(W,H,a,b,G,J,L,G-L,B,J-B,n)

    def __post_init__(self):
        _integer(self.W,self.H,self.a,self.b,self.G,self.J,self.left,self.right,
                 self.bottom,self.top,self.n)
        _require(min(self.W,self.H,self.n) > 0 and gcd(self.a,self.b) == 1, 'positive target and reduced walls')
        _require(1 <= min(self.G,self.J) <= max(self.G,self.J) < min(self.a,self.b), 'label spans')
        _require(0 <= self.left <= self.G and 0 <= self.right <= self.G and
                 0 <= self.bottom <= self.J and 0 <= self.top <= self.J, 'wall labels')
        _require((self.W-self.right+self.left) % self.a == 0 and
                 (self.H+self.top-self.bottom) % self.b == 0, 'inconsistent wall residues')
        _require(self.n*self.a*self.b <= self.W*self.H, 'area bound')
        _require(min(self.X,self.Y) > 0, 'empty anchor board')

    @property
    def X(self):
        return (self.W-self.right+self.left)//self.a

    @property
    def Y(self):
        return (self.H+self.top-self.bottom)//self.b

    @property
    def U(self):
        return pow(self.b,-1,self.a)

    @property
    def Z(self):
        return (self.b*self.U-1)//self.a

    def rectangle(self, box):
        """Check successor and multiplicity rules and compute one anchor step."""
        _integer(box.x,box.y,box.left,box.right,box.bottom,box.top,box.copies)
        i, j = box.right-box.left, box.top-box.bottom
        _require(box.copies > 0 and (box.copies == 1 or i*j > 0), 'ineligible repeated type')
        _require(successor(self.G,self.a,self.U,box.left,box.right), 'horizontal successor')
        _require(successor(self.J,self.b,self.Z,box.bottom,box.top), 'vertical successor')
        w, h = i*self.Z % self.b, j*self.U % self.a
        _require(0 <= box.x < box.x+box.copies*w <= self.X and
                 0 <= box.y < box.y+box.copies*h <= self.Y, 'anchor containment')
        return w,h

    def xcut(self, x, label):
        return self.a*x+label-self.left

    def ycut(self, y, label):
        return self.b*y-label+self.bottom


@dataclass(frozen=True)
class Grid:
    x: int
    y: int
    width: int
    height: int
    u: int
    v: int

    def __post_init__(self):
        _require(min(self.width,self.height) > 0 and self.width % self.u == 0 and
                 self.height % self.v == 0, 'invalid grid dimensions')

    @property
    def count(self):
        return (self.width//self.u)*(self.height//self.v)

    def tile(self, rank):
        _integer(rank)
        if not 0 <= rank < self.count:
            raise IndexError(rank)
        row, col = divmod(rank, self.width//self.u)
        return self.x+col*self.u, self.y+row*self.v, self.u, self.v


@dataclass(frozen=True)
class Packet:
    P: Problem
    box: Box
    w: int
    h: int

    @property
    def x(self):
        return self.P.xcut(self.box.x,self.box.left)

    @property
    def y(self):
        return self.P.ycut(self.box.y,self.box.bottom)

    @property
    def width(self):
        return self.P.a*self.box.copies*self.w+self.box.right-self.box.left

    @property
    def height(self):
        return self.P.b*self.box.copies*self.h+self.box.bottom-self.box.top

    def cell(self, row, col):
        _integer(row,col)
        P, z = self.P,self.box
        if not (0 <= row < z.copies and 0 <= col < z.copies):
            raise IndexError((row,col))
        x = P.xcut(z.x+col*self.w,z.right if col > row else z.left)
        y = P.ycut(z.y+row*self.h,z.top if row > col else z.bottom)
        if row == col:
            return Grid(x,y,P.a*self.w+z.right-z.left,P.b*self.h+z.bottom-z.top,P.b,P.a)
        return Grid(x,y,P.a*self.w,P.b*self.h,P.a,P.b)

    @property
    def horizontal(self):
        return self.box.copies*self.cell(0,0).count

    @property
    def count(self):
        m = self.box.copies
        return self.horizontal + m*(m-1)*self.w*self.h

    def tile(self, rank):
        _integer(rank)
        if not 0 <= rank < self.count:
            raise IndexError(rank)
        diag = self.cell(0,0).count
        if rank < self.horizontal:
            row, inside = divmod(rank,diag)
            return self.cell(row,row).tile(inside)
        cell, inside = divmod(rank-self.horizontal,self.w*self.h)
        row, col = divmod(cell,self.box.copies-1)
        return self.cell(row,col+int(col >= row)).tile(inside)


def sweep(W,H,pieces):
    """Pairwise physical-envelope disjointness without opening any packet."""
    events = []
    for block in pieces:
        x,y = block.x,block.y
        r,t = x+block.width,y+block.height
        _require(0 <= x < r <= W and 0 <= y < t <= H, 'physical containment')
        events.extend(((x,1,y,t),(r,-1,y,t)))
    active = []
    for x,flag,y,t in sorted(events):
        if flag < 0:
            active.remove((y,t))
            continue
        k = bisect_left(active,(y,t))
        _require((k == 0 or active[k-1][1] <= y) and
                 (k == len(active) or t <= active[k][0]), 'physical overlap')
        insort(active,(y,t))


class Certificate:
    """Verify a finite list of boxes. The checked object reads zero-based ranks."""
    def __init__(self, P, records, horizontal=None, mixed=None):
        self.P = P
        self.boxes = tuple(records)
        packets = []
        xs, ys = {0,P.X}, {0,P.Y}
        for z in self.boxes:
            _require(isinstance(z,Box), 'expected Box record')
            w,h = P.rectangle(z)
            packets.append(Packet(P,z,w,h))
            xs.update((z.x,z.x+z.copies*w))
            ys.update((z.y,z.y+z.copies*h))
        xs,ys = sorted(xs),sorted(ys)
        xi,yi = dict(zip(xs,range(len(xs)))),dict(zip(ys,range(len(ys))))
        table = [[None]*(len(xs)-1) for _ in range(len(ys)-1)]
        for blob in packets:
            z = blob.box
            for row in range(yi[z.y], yi[z.y+z.copies*blob.h]):
                for col in range(xi[z.x], xi[z.x+z.copies*blob.w]):
                    _require(table[row][col] is None, 'anchor overlap')
                    table[row][col] = z
        bit = {}
        for row, entries in enumerate(table):
            phase = P.left
            for col,z in enumerate(entries):
                if z is None:
                    bit[row,col] = phase
                elif z.x == xs[col]:
                    _require(phase == z.left, 'horizontal labels')
                    phase = z.right
            _require(phase == P.right, 'right wall')
        free = []
        for col,x in enumerate(xs[:-1]):
            phase = P.bottom
            for row,y in enumerate(ys[:-1]):
                z = table[row][col]
                if z is None:
                    free.append(Grid(P.xcut(x,bit[row,col]),P.ycut(y,phase),
                                     P.a*(xs[col+1]-x),P.b*(ys[row+1]-y),P.a,P.b))
                elif z.y == y:
                    _require(phase == z.bottom, 'vertical labels')
                    phase = z.top
            _require(phase == P.top, 'top wall')
        free.sort(key=lambda g:(g.y,g.x))
        self.parts = tuple(packets+free)
        sweep(P.W,P.H,self.parts)
        self.horizontal = sum(z.horizontal for z in packets)
        total = 0
        self.stops = []
        for block in self.parts:
            total += block.count
            self.stops.append(total)
        _require(P.n == total, 'tile count')
        waste = sum(z.copies*(z.right-z.left)*(z.top-z.bottom) for z in self.boxes)
        waste -= (P.right-P.left)*(P.top-P.bottom)
        _require(P.W*P.H-total*P.a*P.b == waste, 'vacant area')
        if horizontal is not None:
            _integer(horizontal)
            _require(self.horizontal == horizontal, 'orientation count')
        if mixed is not None:
            _require(len(mixed)==P.G and all(len(row)==P.J for row in mixed), 'mixed table shape')
            for i,row in enumerate(mixed):
                for j,val in enumerate(row):
                    _integer(val)
                    _require(val == self.residue_count(i,j), 'mixed table count')

    def residue_count(self, i, j):
        """Vacancies at x = i-left mod a, y = bottom-1-j mod b."""
        _integer(i,j)
        if not 0 <= i < self.P.G or not 0 <= j < self.P.J:
            return 0
        P = self.P
        return (sum(z.copies*signed(z.left,z.right,i)*signed(z.bottom,z.top,j)
                    for z in self.boxes)
                -signed(P.left,P.right,i)*signed(P.bottom,P.top,j))

    def tile(self, rank):
        _integer(rank)
        if not 0 <= rank < self.P.n:
            raise IndexError(rank)
        j = bisect_right(self.stops,rank)
        return self.parts[j].tile(rank-(self.stops[j-1] if j else 0))


def edges(span, modulus, step):
    """List the edges explicitly. Used only by the parameterized analysis."""
    order = sorted(range(span+1), key=lambda i:i*step % modulus)
    return list(zip(order,order[1:]+order[:1]))


def path_lift(order, vec):
    """Solve Vx=vec on one successor cycle, setting the last coefficient to zero."""
    divergence = [vec[0]]+[b-a for a,b in zip(vec,vec[1:])]+[-vec[-1]]
    result, total = [], 0
    for i,j in order:
        total += divergence[i]
        result.append(total)
    return result


def forced_matrix(P, mixed):
    """Compute the unique nonnegative type-count matrix with minimum entry zero.

    A negative maximum turn rejects the instance. Nonnegative counts are only
    necessary. No geometric sufficiency of this arithmetic test is asserted.
    This routine takes an explicit table and uses time polynomial in its size.
    """
    _require(len(mixed)==P.G and all(len(row)==P.J for row in mixed), 'mixed table shape')
    _require(all(type(x) is int and x>=0 for row in mixed for x in row), 'mixed entries')
    _require(sum(map(sum,mixed))==P.W*P.H-P.a*P.b*P.n,'mixed area')
    X=edges(P.G,P.a,P.U)
    Y=edges(P.J,P.b,P.Z)
    n,m=len(X),len(Y)
    w=[(r-l)*P.Z%P.b for l,r in X]
    h=[(t-b)*P.U%P.a for b,t in Y]
    r=[signed(P.left,P.right,i) for i in range(P.G)]
    s=[signed(P.bottom,P.top,j) for j in range(P.J)]
    partial=[path_lift(Y,[mixed[i][j]+r[i]*s[j] for j in range(P.J)]) for i in range(P.G)]
    base=[list(row) for row in zip(*(path_lift(X,list(col)) for col in zip(*partial)))]
    row=[P.Y*u-sum(base[i][j]*h[j] for j in range(m)) for i,u in enumerate(path_lift(X,r))]
    col=[P.X*v-sum(base[i][j]*w[i] for i in range(n)) for j,v in enumerate(path_lift(Y,s))]
    _require(all((val-row[-1])%P.a==0 for val in row),'inconsistent row charges')
    _require(all((val-col[-1])%P.b==0 for val in col),'inconsistent column charges')
    matrix=[[base[i][j]+(row[i]-row[-1])//P.a+(col[j]-col[-1])//P.b for j in range(m)] for i in range(n)]
    low=min(map(min,matrix))
    matrix=[[v-low for v in row] for row in matrix]
    residual=P.X*P.Y-sum(w[i]*h[j]*matrix[i][j] for i in range(n) for j in range(m))
    max_turn=residual//(P.a*P.b)
    horizontal=sum(matrix[i][j]*((r-l)*P.U%P.a)*((t-b)*P.Z%P.b)
                   for i,(l,r) in enumerate(X) for j,(b,t) in enumerate(Y))
    return matrix,horizontal,max_turn
