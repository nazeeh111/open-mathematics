"""Matching primal and dual placement certificates on a width-threshold family.

Run python3 -B exact137.py. Only integer arithmetic is needed for replay.
Input u >= 2 gives (W,H,a,b)=(60u+17,13u+4,3u+1,4u+1).
The seed board is 137 by 30, with rectangles 9 by 7 and 7 by 9.
A run (x,y,w,h,k,c) means k adjacent w by h tiles, starting at (x,y),
each with multiplicity c in units of 1/7. Each price atom is worth 1/7.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

# Each entry (x,k,c) encodes one horizontal run.
BANDS = (
    (9, 7, 0, ((0,15,5), (0,12,1), (0,6,1), (110,3,1))),
    (9, 7, 7, ((0,9,2), (0,6,3), (56,9,1), (82,3,2), (91,2,1), (110,3,1))),
    (9, 7, 9, ((56,9,1),)),
    (7, 9, 0, ((54,8,1), (109,4,1))),
    (7, 9, 7, ((0,13,1), (0,8,1), (54,4,2), (81,8,2), (109,4,2))),
    (9, 7,23, ((0,6,2), (56,9,4), (77,2,1), (110,3,2))),
    (9, 7,16, ((0,6,2), (56,9,3), (56,4,1), (110,3,2))),
    (9, 7,14, ((0,9,3), (0,6,2), (82,3,2), (92,5,1))),
    (7, 9,21, ((0,11,1), (0,8,4), (54,8,2), (95,6,1))),
    (7, 9,14, ((81,8,1),)),
)

# Row and inclusive x residues modulo nine. Also mark each half-turn image.
MARKS = ((6,2,8),(8,0,1),(13,3,7),(14,2,2))


def require(condition):
    if not condition:
        raise ValueError("Failed an exact certificate check.")


def dimensions(u):
    if type(u) is not int or u < 2:
        raise ValueError("Expected an integer u >= 2.")
    a,b=3*u+1,4*u+1
    return 60*u+17,13*u+4,b,a,a,b


def patterns(L,a,b):
    return {(i,j) for i in range(L//a+1) for j in range((L-i*a)//b+1)}


def transfers(X,xsmall,xlarge,Y,ysmall,ylarge):
    """Transport origins forward, and pull a source atom back from the reverse map."""
    indices=patterns(X,xsmall,xlarge)
    require(indices==patterns(Y,ysmall,ylarge))
    pairs=[(i*xsmall+j*xlarge,i*ysmall+j*ylarge) for i,j in indices]
    def start(x):
        return max(v for t,v in pairs if t<=x)
    def mark(x):
        return min(v for t,v in pairs if t>x)-1
    return start,mark


def seed():
    runs=[(x,y,w,h,k,c) for w,h,y,rows in BANDS for x,k,c in rows]
    atoms=[(x,y) for y,l,r in MARKS for x in range(137) if l<=x%9<=r]
    return runs,atoms+[(136-x,29-y) for x,y in atoms]


def certificate(u):
    W,H,b,a,_,_=dimensions(u)
    if u==2:
        return seed()
    X,I=transfers(137,7,9,W,a,b)
    Y,J=transfers(30,7,9,H,a,b)
    source,prices=seed()
    runs=[(X(x),Y(y),b if w==9 else a,a if h==7 else b,k,c)
          for x,y,w,h,k,c in source]
    return runs,[(I(x),J(y)) for x,y in prices]


def board_shape(board):
    require(type(board) in (tuple,list) and len(board)==6)
    require(all(type(t) is int and t>0 for t in board))
    W,H,w,h,v,d=board
    require((v,d)==(h,w) and min(W,H)>=max(w,h))
    return W,H,w,h,v,d


def grid_check(board,runs):
    W,H,w,h,v,d=board_shape(board)
    require(type(runs) in (tuple,list))
    require(all(type(run) in (tuple,list) and len(run)==6 for run in runs))
    events=Counter()
    mass=0
    for x,y,p,q,k,c in runs:
        require(all(type(i) is int for i in (x,y,p,q,k,c)))
        require((p,q) in ((w,h),(v,d)) and k>0 and 0<c<=7)
        require(0<=x<=W-k*p and 0<=y<=H-q)
        mass+=k*c
        events[x,y]+=c
        events[x+k*p,y]-=c
        events[x,y+q]-=c
        events[x+k*p,y+q]+=c
    require(mass==454)
    levels=sorted({y for x,y in events})
    profile=Counter()
    for x in sorted({x for x,y in events}):
        load=0
        for y in levels:
            profile[y]+=events[x,y]
            load+=profile[y]
            require(0<=load<=7)
        require(load==0)
    require(not any(profile.values()))


def price_check(board,atoms,full=False):
    W,H,w,h,v,d=board_shape(board)
    require(type(atoms) in (tuple,list) and len(atoms)==454)
    require(all(type(pt) in (tuple,list) and len(pt)==2 for pt in atoms))
    atoms=tuple(map(tuple,atoms))
    for x,y in atoms:
        require(type(x) is type(y) is int and 0<=x<W and 0<=y<H)
    if full:
        sums=[[0]*(W+1) for _ in range(H+1)]
        for x,y in atoms:
            sums[y+1][x+1]+=1
        for i in range(1,H+1):
            for j in range(1,W+1):
                sums[i][j]+=sums[i-1][j]+sums[i][j-1]-sums[i-1][j-1]
    trials=0
    for p,q in ((w,h),(v,d)):
        low=len(atoms)
        if full:
            for x,y in product(range(W-p+1),range(H-q+1)):
                z=sums[y+q][x+p]-sums[y+q][x]-sums[y][x+p]+sums[y][x]
                low=min(low,z)
                trials+=1
        else:
            # A positive price can drop only immediately after a marked coordinate.
            xs={0}|{x+1 for x,y in atoms if x+1<=W-p}
            ys={0}|{y+1 for x,y in atoms if y+1<=H-q}
            for x,y in product(xs,ys):
                low=min(low,sum(x<=i<x+p and y<=j<y+q for i,j in atoms))
                trials+=1
        require(low==7)
    return trials


def check(board,runs,atoms,full=False):
    grid_check(board,runs)
    return price_check(board,atoms,full)


if __name__=='__main__':
    source,marks=seed()
    require(certificate(2)==(source,marks))
    print("Seed runs and atoms",len(source),len(marks))
    counts=Counter()
    for x,y,w,h,k,c in source:
        counts[w,h]+=k*c
    print("Sevenths by orientation",dict(counts))
    for u in (2,3,10,17,100,2**4096+13):
        data=dimensions(u)
        runs,atoms=certificate(u)
        all_cells=u in (2,10)
        tested=check(data,runs,atoms,all_cells)
        label=str((data[0],data[1],data[3],data[2])) if u<1000 else f"{u.bit_length()}-bit u"
        print(label, 'all placements' if all_cells else 'critical anchors',tested)
    print("Exact placement value",Fraction(len(marks),7))
