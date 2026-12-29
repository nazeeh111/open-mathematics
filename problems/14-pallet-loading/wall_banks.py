"""Two rounds of integral cuts for the uniform one-tile bound.

The complete blocks are counted by division. Individual strip cells are not
expanded. In a residual case, small_pairs() visits the bounded list of equal
areas and replacements() supplies their stable lattice dissections. Reading
axes refer to a common orientation of the two projection tables.
"""
from dataclasses import dataclass
from math import gcd

from pumping import rounded
from equal_area import area, match, require, Rows
from lattice_pairs import StablePair, basis
from paired import _List

C = 4096
RATIO = 1 << 20


def total(parts):
    return sum(x*y for x, y in parts)


def nonempty(parts):
    return tuple((x,y) for x,y in parts if x*y)


def product(W, H, m):
    w, h = W % m, H % m
    return (w,h) if w+h <= m else (m-w,m-h)


@dataclass(frozen=True)
class Inputs:
    lists: tuple
    initial_matches: tuple
    transposed: bool
    X: int
    Y: int
    S: int


def prepare(W, H, a, b, k):
    """Trim only parts divisible by a. A transposition exchanges both reading axes."""
    u, v = product(W, H, b)
    turn = u < v
    if turn:
        W,H,u,v = H,W,v,u
    r,s = product(W,H,a)
    right = [(u,v),(b,(k-u*v)//b)]
    same = []
    if k >= 8*a*a:
        U,V = max(right,key=lambda rect: rect[0]*rect[1])
        require(U >= V and U >= 2*a, "large product reduction")
        h = min(V,(a+1)//2)
        w = ((a + 2*h - 1)//(2*h))*a
        require(w <= U and 2*w*h >= a*a and w*h <= a*a, "reserved corner")
        outside = right.copy()
        outside.remove((U,V))
        outside.extend(((U-w,V),(w,V-h)))
        right = [(w,h)]
        for x,y in outside:
            i,j = x%a,y%a
            same.extend(nonempty(((x-i,y),(i,y-j))))
            right.append((i,j))
    right = nonempty(right)
    S = total(right)
    require(S+total(same)==k and S>=r*s and (S-r*s)%a==0,"trimmed area")
    left = nonempty(((r,s),(a,(S-r*s)//a)))
    require(total(left)==S and len(same)<=6 and len(right)<=4, "input list size")
    X,Y = map(max,zip(*(left+right)))
    if X < Y:
        turn = not turn
        left,right,same = [tuple((h,w) for w,h in parts) for parts in (left,right,same)]
        X,Y = Y,X
    return Inputs((left,right),tuple(same),turn,X,Y,S)


@dataclass(frozen=True)
class Cut:
    complete: int
    corners: tuple
    right: int
    top: int
    count: int


def cut_list(rects, w, h):
    """Record widths of height-h strips and heights of width-w strips."""
    complete = right = top = count = 0
    corners = []
    for x,y in rects:
        cols,u = divmod(x,w)
        rows,v = divmod(y,h)
        complete += cols*rows
        if u and v:
            corners.append((u,v))
        if u:
            right += u*rows
            count += rows
        if v:
            top += v*cols
            count += cols
    require(total(rects) == complete*w*h + right*h + top*w + total(corners),
            "four regions")
    return Cut(complete,tuple(corners),right,top,count)


@dataclass(frozen=True)
class Round:
    small: tuple
    remaining: tuple
    cost: int


def round_cuts(lists, w, h, capacities, reserves):
    """Reserve two sequences, each of the stated capacity, and extra full cells.

    The capacities are already part of the complete cells of the source
    rectangles, except in the second round when paid by negative reserves.
    """
    parts = [cut_list(row,w,h) for row in lists]
    balance = sum(r.right*h+r.top*w for r in parts)
    small, remaining = [], []
    for i,(cells,cut) in enumerate(zip(capacities,parts)):
        source = parts[1-i]
        r,q = (-source.right)%w,(-source.top)%h
        used = ((source.right+r)//w, (source.top+q)//h)
        require(max(used)<=cells, "strip sequence exhausted")
        items = cut.corners + nonempty(((r,h),(w,q)))
        whole = cut.complete - sum(used) - reserves
        require(whole >= 0, "too few complete cells")
        require(whole*w*h+total(items)+balance+reserves*w*h == total(lists[i]),
                "strip area conservation")
        small.append(items)
        remaining.append(whole)
    return Round(tuple(small),tuple(remaining),2*sum(s.count for s in parts))


class BankPlan:
    """Compressed accounting for a target loss on sorted, coprime tile sides."""
    def __init__(self,W,H,a,b,K):
        if not all(type(v) is int and v>0 for v in (W,H,a,b,K)):
            raise ValueError("positive integer target loss and dimensions required")
        if not 2<=a<b or gcd(a,b)!=1:
            raise ValueError("expected normalized coprime sides 2 <= a < b")
        p = a*b
        star = rounded(W,H,a,b)
        if K<star or (W*H-K)%p or K>=W*H:
            raise ValueError("loss must meet the rounded bound and give a positive count")
        self.a,self.b,self.K = a,b,K
        self.k = star+p if star<p<=K else star
        self.B = (p+K-1)//K
        self.inputs = prepare(W,H,a,b,self.k)
        X,Y,S = self.inputs.X,self.inputs.Y,self.inputs.S
        require(X<=8*b and Y<=8*a and X*Y<=16*self.B*S and X<=128*self.B*Y,
                "proportions")
        self.first = self.second = None
        self.smalls = ((),())
        self.request_limit = self.slots = 0
        if S<C*X:
            self.count_limit = len(self.inputs.initial_matches)+8*Y
            require(self.count_limit<10**12*self.B,"unit-row estimate")
            return

        m0,n0 = S//(C*Y),S//(C*X)
        d = self.D = max(1,n0//RATIO)
        m = self.M = (m0//d)*d
        n = self.N = (n0//d)*d
        require(1<=d<=n<=m and m < (1<<30)*self.B*d and m<=512*self.B*n,
                "cell sizes")
        capacities = []
        for rects in self.inputs.lists:
            u,v = max(rects,key=lambda rect: rect[0]*rect[1])
            cols,rows = u//m,v//n
            require(min(cols,rows)>=1024, "reserve space")
            capacities.append((cols//4)*rows)

        # Two groups of six cells, a correction cell and 32 by 32 spare cells.
        self.first = first = round_cuts(self.inputs.lists,m,n,capacities,12+1+32**2)
        leftover = abs(first.remaining[0]-first.remaining[1])
        require(leftover<=6 and max(map(len,first.small))<=6, "first remainders")
        per_cell = m*n//(d*d)
        self.second = second = round_cuts(first.small,d,d,(6*per_cell,)*2,-12*per_cell)
        require(max(map(len,second.small))<=8, "second remainders")

        small0,small1 = second.small
        excess, remainder = divmod(total(small0)-total(small1), d*d)
        require(not remainder and abs(excess)<=8, "small-square correction")
        self.smalls = (small0+((d,d),)*max(0,-excess),
                       small1+((d,d),)*max(0,excess))
        require(total(self.smalls[0])==total(self.smalls[1]), "corner alignment")
        q0,q1 = second.remaining
        q0 += (1+max(0,first.remaining[0]-first.remaining[1]))*per_cell-max(0,-excess)
        q1 += (1+max(0,first.remaining[1]-first.remaining[0]))*per_cell-max(0,excess)
        require(q0==q1 and q0>=0,"last columns")
        if d>1:
            require(30000*d<=a and n//d>=RATIO-1, "basis cap")
            side = 120000*d
            self.slots = (32*m//side)*(32*n//side)
            self.request_limit = max(0,sum(map(len,self.smalls))-1)*734
            require(self.request_limit<=22754<=self.slots, "small-square slots")
        else:
            require(self.smalls == ((),()),"unit cells have no tails")
        self.count_limit = (len(self.inputs.initial_matches)+first.cost+min(first.remaining)
                            +second.cost+self.request_limit*3006+4+52*m//d)
        require(self.count_limit<10**12*self.B, "transition estimate")

    def small_pairs(self):
        """Enumerate the bounded list of small input pairs before replacement."""
        if not self.smalls[0]:
            return
        left, right = [_List(slots,()) for slots in self.smalls]
        def visit(owner):
            for rect in owner.original:
                yield Rows(owner,rect)
        a,b = visit(left),visit(right)
        u,v = next(a,None),next(b,None)
        count = 0
        while u is not None and v is not None:
            n = min(u.size,v.size)
            pieces = list(u.pieces(n)),list(v.pieces(n))
            for p,q in match(left,right,*pieces):
                require(area(p)==area(q) and max(p.w,p.h,q.w,q.h)<=self.D,
                        "small pair dimensions")
                left.pop(p)
                right.pop(q)
                yield p,q
                count += 1
            if not u.size:
                u = next(a,None)
            if not v.size:
                v = next(b,None)
        require(not left.items and not right.items and count<=self.request_limit,
                "incomplete small dissection")

    def replacements(self):
        """Both reading axes may be transposed. Restore them for local arrays."""
        if not self.smalls[0]:
            return
        data = basis(self.a,self.b,self.D)
        def shape(box):
            return (box.h,box.w) if self.inputs.transposed else (box.w,box.h)
        for p,q in self.small_pairs():
            yield StablePair(data,shape(p),shape(q))
