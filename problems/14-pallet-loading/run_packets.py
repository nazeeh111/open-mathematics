"""Binary orders for signed packet runs. See forced-crossings.tex.

Read or verify the five original positive integers and a bit string.
The structural part uses orders and clipped gaps. Finding a suffix is a
separate search. The reader only solves linear equations and inequalities.
"""
from dataclasses import dataclass
from itertools import pairwise

from diagonal_packets import Board, Packet, Packing, initial, sign
from small_rows import Equations, require


@dataclass(frozen=True)
class Mark:
    """A retained box (0..3) or a derived row (4,5) or column (6,7) run."""
    kind: int
    left: int
    bottom: int
    right: int
    top: int


def rectangle(board, box):
    label = 2*initial(box.sx)+initial(box.sy)
    return Mark(label,*board.span(box))


def _lengths(board):
    return min(board.Z,board.b-board.Z),min(board.U,board.a-board.U)


def _signs(label):
    return sign(label//2),sign(label%2)


def _overlap(i,j):
    return max(i[0],j[0])<min(i[1],j[1])


def _corridors(geo, barriers, side, axis):
    """Slot axis 1 gives rows, axis 0 gives columns. Preserve obstacle IDs."""
    other = 1-axis
    cuts = sorted({0,side[axis]} | {v for i in barriers for v in geo[i][axis]})
    live = {}
    for a,b in pairwise(cuts):
        visible = sorted((geo[i][other],i) for i in barriers
                         if _overlap(geo[i][axis],(a,b)))
        gaps = {}
        left,end = -1,0
        for (x,y),right in visible+[((side[other],)*2,-2)]:
            require(end<=x)
            if end<x:
                key = left,right
                gaps[key] = live.pop(key,(a,(end,x)))
            left,end = right,y
        for start,width in live.values():
            yield (start,a),width
        live = gaps
    for start,width in live.values():
        yield (start,side[axis]),width


def _lists(board, boxes, geo, axis):
    barriers = {i for i,z in enumerate(boxes) if (z.sx,z.sy)!=(board.small,board.small)}
    side = board.X,board.Y
    for slot,width in _corridors(geo,barriers,side,axis):
        hits = [i for i,g in enumerate(geo)
                if i not in barriers and _overlap(g[axis],slot) and _overlap(g[1-axis],width)]
        if not hits:
            continue
        hits.sort(key=lambda i:geo[i][axis])
        require(geo[hits[0]][axis][0]<=slot[0] and slot[1]<=geo[hits[-1]][axis][1])
        yield hits


def _geometry(board, boxes):
    return [((x,r),(y,t)) for x,y,r,t in map(board.span,boxes)]


def select(board, boxes):
    """Keep barriers, extremes, heavy packets and every unblocked unit.

    The input is a valid packet list. Shortening it by cycle transfers
    beforehand is a separate operation in the existence proof.
    """
    board.panels(boxes)
    geo = _geometry(board,boxes)
    keep = {i for i,z in enumerate(boxes)
            if z.m>1 or (z.sx,z.sy)!=(board.small,board.small)}
    directions = {}
    for a in (0,1):
        for seq in _lists(board,boxes,geo,a):
            keep.update((seq[0],seq[-1]))
            for i,j,k in zip(seq,seq[1:],seq[2:]):
                u,v,w = (geo[g][1-a][0] for g in (i,j,k))
                directions[j,a] = int(u<v<w)-int(u>v>w)
    for i in range(len(boxes)):
        if i not in keep and directions.get((i,0),0)*directions.get((i,1),0)!=-1:
            keep.add(i)
    return [rectangle(board,boxes[i]) for i in sorted(keep)]


def _runs(board, boxes):
    """An empty interval between consecutive retained slots specifies a run."""
    geo = _geometry(board,boxes)
    for axis in (0,1):
        seen = set()
        for seq in _lists(board,boxes,geo,axis):
            for i,j in pairwise(seq):
                a,b = geo[i][axis][1],geo[j][axis][0]
                require(a<=b)
                if a==b:
                    continue
                require(i not in seen)
                seen.add(i)
                u,v = geo[i][1-axis],geo[j][1-axis]
                down = u[0]>v[0]
                if down:
                    u,v = v,u
                c,d = u[1],v[0]
                require(c<d)
                if axis==0:
                    yield Mark(6+down,a,c,b,d)
                else:
                    yield Mark(4+down,c,a,d,b)


def _targets(board, marks):
    """Reconstruct the forced intersections. The result is still untrusted."""
    ell,h = _lengths(board)
    rows,cols,boxes = {},{},[]
    for j,v in enumerate(marks):
        require(0<=v.left<v.right<=board.X and 0<=v.bottom<v.top<=board.Y)
        if v.kind<4:
            sx,sy = _signs(v.kind)
            m = (v.right-v.left)//ell if sx==sy==board.small else 1
            p = Packet(v.left,v.bottom,sx,sy,m)
            require(rectangle(board,p)==v)
            boxes.append(p)
        else:
            raise ValueError("unknown box type")
    marks = list(_runs(board,boxes))
    for j,v in enumerate(marks):
        (rows if v.kind<6 else cols)[j] = []
    for i in rows:
        r = marks[i]
        for j in cols:
            c = marks[j]
            if ((r.kind^c.kind)&1 and max(r.left,c.left)<min(r.right,c.right)
                    and max(r.bottom,c.bottom)<min(r.top,c.top)):
                rows[i].append(j)
                cols[j].append(i)
    xs = {}
    for j,adj in cols.items():
        c = marks[j]
        require(adj and c.right-c.left==ell*len(adj))
        order = sorted(adj,key=lambda i:marks[i].bottom)
        require(all(marks[u].top<=marks[v].bottom for u,v in pairwise(order)))
        if c.kind%2:
            order.reverse()
        for k,i in enumerate(order):
            xs[i,j] = c.left+k*ell
    for i,adj in rows.items():
        r = marks[i]
        require(adj and r.top-r.bottom==h*len(adj))
        order = sorted(adj,key=lambda j:marks[j].left)
        require(all(marks[u].right<=marks[v].left for u,v in pairwise(order)))
        if r.kind%2:
            order.reverse()
        for k,j in enumerate(order):
            boxes.append(Packet(xs[i,j],r.bottom+k*h,board.small,board.small))
    return boxes


def _residues(size, edges):
    # (i,j,c) means residue[j] <= residue[i]+c. Translate the zero mark to 0.
    r = [0]*size
    for _ in range(size):
        changed = False
        for i,j,c in edges:
            if r[j]>r[i]+c:
                r[j] = r[i]+c
                changed = True
        if not changed:
            return [v-r[0] for v in r]
    raise ValueError("impossible residue order")


def _head(board, marks):
    d = len(marks)
    require(d>0)
    count = 2*d+2
    width = (count-1).bit_length()
    labels = [v.kind for v in marks]
    require(all(type(x) is int and 0<=x<4 for x in labels))
    parts = [format(board.flags,"02b"), "1"*d+"0"]
    parts.extend(format(k,"02b") for k in labels)
    pos = [[0,board.X],[0,board.Y]]
    for v in marks:
        pos[0].extend((v.left,v.right))
        pos[1].extend((v.bottom,v.top))
    for xy,step in zip(pos,_lengths(board)):
        require(all(type(v) is int and 0<=v<=xy[1] for v in xy))
        residues = [x%step for x in xy]
        rank = {x:j for j,x in enumerate(sorted(set(residues)))}
        q = [x//step for x in xy]
        perm = sorted(range(count),key=q.__getitem__)
        gaps = [min(q[v]-q[u],d+1) for u,v in pairwise(perm)]
        for x in [rank[v] for v in residues]+perm+gaps:
            parts.append(format(x,"0%db"%width))
    return "".join(parts),pos


class _Pattern:
    def __init__(self, A,B,a,b,word):
        require(type(word) is str and len(word)>=4 and not set(word)-{"0","1"})
        board = self.board = Board(A,B,a,b,int(word[:2],2))
        d = word.find("0",2)-2
        require(d>=1)
        count = self.count = 2*d+2
        width = (count-1).bit_length()
        self.end = 3+3*d+2*(3*count-1)*width
        require(len(word)>=self.end)
        p = d+3
        def take(k):
            nonlocal p
            v = int(word[p:p+k],2)
            p += k
            return v
        labels = self.labels = [take(2) for _ in range(d)]
        eq = self.eq = Equations(2*count)
        self.large, self.r = [], []
        self.weights = {j:eq.new() for j,z in enumerate(labels)
                        if _signs(z)==(board.small,board.small)}
        axes = zip((board.X,board.Y),_lengths(board),(board.b,board.a))
        for axis,(side,step,mod) in enumerate(axes):
            rank = [take(width) for _ in range(count)]
            perm = [take(width) for _ in range(count)]
            gaps = [take(width) for _ in range(count-1)]
            require(set(rank)==set(range(max(rank)+1)) and rank[0]==0)
            require(sorted(perm)==list(range(count)))
            require(all(g<=d+1 for g in gaps))
            offset = axis*count
            wall,rem = divmod(side,step)
            constraints = [(0,1,rem),(1,0,-rem)]
            eq.equal(0,(offset,1))
            eq.equal(wall,(offset+1,1))
            for i in range(count):
                constraints.extend(((0,i,step-1),(i,0,0)))
            for i,j in pairwise(sorted(range(count),key=rank.__getitem__)):
                constraints.append((j,i,-int(rank[i]!=rank[j])))
                if rank[i]==rank[j]:
                    constraints.append((i,j,0))
            for (i,j),g in zip(pairwise(perm),gaps):
                t = [(offset+j,1),(offset+i,-1)]
                if g>d:
                    self.large.append((offset+i,offset+j,g))
                    t.append((eq.new(),-1))
                eq.equal(g,*t)
            for j,z in enumerate(labels):
                i = 2*j+2
                left,right = offset+i,offset+i+1
                if j in self.weights:
                    delta = 0
                    eq.equal(1,(right,1),(left,-1),(self.weights[j],-1))
                else:
                    length = step if _signs(z)[axis]==board.small else mod-step
                    carry = int(rank[i+1]<rank[i])
                    blocks,tail = divmod(length,step)
                    delta = tail-carry*step
                    eq.equal(blocks+carry,(right,1),(left,-1))
                constraints.extend(((i,i+1,delta),(i+1,i,-delta)))
            self.r.append(_residues(count,constraints))
            # Bound the potential system even for malformed headers.
            require(all(g==0 for g in gaps[:perm.index(0)]))
            require(all(g==0 for g in gaps[perm.index(1):]))
        require(p==self.end)

    def point(self, pos):
        q = [z//step for xy,step in zip(pos,_lengths(self.board)) for z in xy]
        z = list(q)
        z.extend(q[2*j+3]-q[2*j+2]-1 for j in self.weights)
        z.extend(q[j]-q[i]-g for i,j,g in self.large)
        require(self.eq.valid(z))
        return tuple(z)

    def boxes(self, z):
        coords = []
        for t,(r,step) in enumerate(zip(self.r,_lengths(self.board))):
            coords.append([z[t*self.count+i]*step+v for i,v in enumerate(r)])
        x,y = coords
        marks = [Mark(label,x[i],y[i],x[i+1],y[i+1])
                 for i,label in zip(range(2,self.count,2),self.labels)]
        return _targets(self.board,marks)

    def solution(self):
        bound = max(self.board.X,self.board.Y).bit_length()
        z = self.eq.least(bound)
        require(z is not None, "no integral quotients")
        suffix = self.eq.describe(z)
        require(suffix is not None, "basis bound failed")
        return suffix


def find_suffix(A,B,a,b,header):
    """Complete a structural header if possible. This is exponential search."""
    spec = _Pattern(A,B,a,b,header)
    require(spec.end==len(header))
    suffix = spec.solution()
    read(A,B,a,b,1,header+suffix)
    return suffix


def encode(A,B,a,b,marks,flags=0):
    """Retain the layout orders. If needed, choose another point in their class."""
    board = Board(A,B,a,b,flags)
    head,pos = _head(board,marks)
    spec = _Pattern(A,B,a,b,head)
    z = spec.point(pos)
    board.panels(spec.boxes(z))
    suffix = spec.eq.describe(z)
    if suffix is None:
        suffix = spec.solution()
    read(A,B,a,b,1,head+suffix)
    return head+suffix


def read(A,B,a,b,n,word):
    spec = _Pattern(A,B,a,b,word)
    z = spec.eq.restore(word[spec.end:])
    return Packing(spec.board,n,spec.board.panels(spec.boxes(z)))


def verify(A,B,a,b,n,word):
    try:
        read(A,B,a,b,n,word)
        return True
    except ValueError:
        return False
