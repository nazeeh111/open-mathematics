"""Marked lines for a quadratic certificate in normalized waste.

Use the companion modules waste_kernel.py and stair_reader.py. All five
input fields are positive Python ints. Certificate words are bytes with
most-significant bits first, followed by fewer than eight zero pad bits.
"""
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from math import gcd

import waste_kernel as wk
import stair_reader


def require(condition, message='invalid marked-line certificate'):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Scheme:
    W:int
    H:int
    a:int
    b:int
    k:int
    flip:bool
    bands:bool

    @classmethod
    def make(cls, core):
        W,H,a,b,n=core
        flip=W<H
        if flip:
            W,H=H,W
        k=W*H-n*a*b
        require(2<=a<b and gcd(a,b)==1 and k>0 and b<=6*k,'unexpected kernel')
        p=a*b
        C=wk.LARGE_WALL
        bands=H>=p and W<=5*a*C*p and W*H<=5*a*(C*p)**2
        require(bands or H<C*p,'unexpected kernel dimensions')
        return cls(W,H,a,b,k,flip,bands)

    @property
    def d(self):
        return self.W.bit_length()

    @property
    def p(self):
        return self.a*self.b

    @property
    def cap(self):
        """Data bits before byte padding. This bound uses no certificate fields."""
        T=self.W//self.p if self.bands else self.k
        q=self.H//self.p
        return (T*(self.H//self.a)+self.k*(self.b-1)
                +self.d*(10*self.k+2*(T+2*self.k)*(1+2*q)))

    @property
    def guard(self):
        return 2*self.k*self.d,(self.cap+7)//8


def limits(A,B,u,v,n):
    """Return the lower data-bit guard and upper byte guard for a word."""
    R=wk.reduce_pallet(A,B,u,v,n)
    return (0,0) if R.answer is not None else Scheme.make(R.core).guard


class Bits:
    def __init__(self,d,raw=None):
        self.d=d
        self.write=raw is None
        self.raw=bytearray() if self.write else raw
        self.i=0

    def bit(self,value=0):
        b=self.i//8
        mask=128>>(self.i%8)
        self.i+=1
        if self.write:
            require(value in (0,1))
            if b==len(self.raw):
                self.raw.append(0)
            if value:
                self.raw[b]|=mask
        require(b<len(self.raw),'truncated word')
        return int(bool(self.raw[b]&mask))

    def number(self,value=0):
        if self.write:
            require(0<=value<1<<self.d,'field exceeds the coordinate bound')
        out=0
        for i in range(self.d-1,-1,-1):
            out=2*out+self.bit((value>>i)&1)
        return out

    def finish(self,cap):
        require(self.i<=cap and (self.i+7)//8==len(self.raw),'noncanonical length')
        if self.i%8:
            require(self.raw[-1]%(1<<(8-self.i%8))==0,'nonzero padding')


def reduce_phases(word,mod):
    """Return the unique reduced phase list and reversed deletion history."""
    stack=[]
    counts=[]
    history=[]
    for phase in word:
        c=counts[-1]+1 if stack and stack[-1]==phase else 1
        stack.append(phase)
        counts.append(c)
        if c==mod:
            del stack[-mod:]
            del counts[-mod:]
            history.append((len(stack),phase))
    history.reverse()
    return stack,history


def restore(bits,state,mod,limit,q,target=None):
    """Insert constant runs at their zero-based ranks in the evolving word."""
    history=[]
    if bits.write:
        normal,history=reduce_phases(target,mod)
        require(normal==state,'computed phase disagrees with source')
    n=bits.number(len(history)) if q else 0
    require(n<=q and len(state)+mod*n<=limit,'impossible phase count')
    out=state.copy()
    for j in range(n):
        rank,phase=history[j] if bits.write else (0,0)
        rank,phase=bits.number(rank),bits.number(phase)
        require(rank<=len(out) and phase<mod,'bad phase insertion')
        out[rank:rank]=[phase]*mod
    if bits.write:
        require(out==target,'phase restoration mismatch')
    return out


def advance(bits,phase,mod,h,base,old,new,before,after,starts):
    """Update one projection. old and new are the two support intervals."""
    changes=defaultdict(int)
    changes[0]+=old[0]-new[0]
    changes[len(base)]+=new[1]-old[1]
    for holes,sign in [(before,1),(after,-1)]:
        for pos in holes:
            rank=bits.number(bisect_left(starts,pos) if bits.write else 0)
            require(rank<=len(base),'bad vacancy rank')
            changes[rank]+=sign
    inv=pow(h,-1,mod)
    word=[]
    prev=0
    for rank in sorted(changes):
        word.extend(base[prev:rank])
        word.extend([phase]*((changes[rank]*inv)%mod))
        prev=rank
    return reduce_phases(word,mod)[0]


def cells(rect):
    x,y,w,h=rect
    for i in range(x,x+w):
        for j in range(y,y+h):
            yield i,j


def turn(rect,flip):
    x,y,w,h=rect
    return (y,x,h,w) if flip else rect


def source(S,grids):
    """Fill the kernel board only. check_grids is performed by encode."""
    tiles={}
    for x,y,w,h,columns,rows in grids:
        for i in range(columns):
            for j in range(rows):
                t=turn((x+i*w,y+j*h,w,h),S.flip)
                for p in cells(t):
                    tiles[p]=t
    return tiles


def scan(S,tiles,axis,t,available):
    """Encoder-only scan. The ordered coordinates are fixed, then transverse."""
    positions=[[],[]]
    phases=[[],[]]
    orientations=[]
    pos,right=available
    while pos<right:
        tile=tiles.get((pos,t) if axis else (t,pos))
        if tile is None:
            pos+=1
            continue
        x,y,w,h=turn(tile,axis)
        require(y==pos and y+h<=right,'clipped source tile')
        kind=int(h==S.b)
        orientations.append(kind)
        positions[kind].append(y)
        phases[kind].append(x%w)
        pos+=h
    return positions,phases,orientations


def reserve(S,holes,occupied,rect,allow_duplicate=True):
    x,y,w,h=rect
    require((w,h) in ((S.a,S.b),(S.b,S.a)) and
            0<=x<=S.W-w and 0<=y<=S.H-h,'outside kernel')
    if allow_duplicate and occupied.get((x,y))==rect:
        return
    for c in cells(rect):
        require(c not in holes and c not in occupied,'collision')
        occupied[c]=rect


def line_tiles(S,bits,axis,t,available,holes,phases,orientations):
    """Consume a bit per tile, advancing over the known vacancies."""
    i=[0,0]
    pos,end=available
    number=0
    while pos<end:
        if pos in holes:
            pos+=1
            continue
        kind=bits.bit(orientations[number] if bits.write else 0)
        number+=1
        require(i[kind]<len(phases[kind]),'missing phase')
        h,w=(S.a,S.b) if kind==0 else (S.b,S.a)
        phase=phases[kind][i[kind]]
        i[kind]+=1
        require(pos+h<=end,'tile past line end')
        start=t-(t-phase)%w
        yield turn((start,pos,w,h),axis)
        pos+=h
    require(i==[len(s) for s in phases],'unused phase')


def sweep(S,bits,axis,marks,ranges,vacancies,holes,occupied,tiles):
    """Axis zero scans columns. Axis one scans rows within a single stripe."""
    if not marks:
        return
    last=max(marks)
    words=[[],[]]
    previous=[[],[]]
    starts=[[],[]]
    before=()
    old=(0,0)
    q=0 if axis else S.H//S.p
    for t in range(last+1):
        interval=ranges(t)
        left,right=interval
        after=vacancies.get(t,())
        require(0<=left<=right and all(left<=c<right for c in after),'bad support')
        dirty=bool(before or after)
        for j,(h,w) in enumerate(((S.a,S.b),(S.b,S.a))):
            base=previous[j] if dirty else words[j]
            words[j]=advance(bits,t%w,w,h,base,old,interval,before,after,starts[j])
            require(len(words[j])*h<=right-left,'excessive reduced word')
        if t in marks or (t<last and (after or vacancies.get(t+1))):
            starts,targets,mix=scan(S,tiles,axis,t,interval) if bits.write else (
                [[],[]],[None,None],None)
            previous=[restore(bits,words[j],w,(right-left)//h,q,targets[j])
                      for j,(h,w) in enumerate(((S.a,S.b),(S.b,S.a)))]
            require(len(previous[0])*S.a+len(previous[1])*S.b+len(after)==right-left,
                    'incorrect line length')
            if t in marks:
                for rect in line_tiles(S,bits,axis,t,interval,set(after),previous,mix):
                    reserve(S,holes,occupied,rect)
        before=after
        old=interval


def record(S,bits,tiles=None):
    """Encode or decode the vacancy list and the two families of line records."""
    src=iter((x,y) for x in range(S.W) for y in range(S.H) if (x,y) not in tiles) if bits.write else None
    holes=set()
    columns=defaultdict(list)
    stripes=defaultdict(lambda:defaultdict(list))
    last=(-1,-1)
    for _ in range(S.k):
        x,y=next(src) if bits.write else (0,0)
        x,y=bits.number(x),bits.number(y)
        require(x<S.W and y<S.H and (x,y)>last,'vacancy order or bounds')
        last=x,y
        holes.add(last)
        columns[x].append(y)
        if S.bands and x%S.p!=S.p-1:
            stripes[x//S.p][y].append(x)
    marks=range(S.p-1,S.W,S.p) if S.bands else set(columns)
    occupied={}
    sweep(S,bits,0,marks,lambda t:(0,S.H),columns,holes,occupied,tiles)
    for index in sorted(stripes):
        rows=stripes[index]
        lo=index*S.p
        hi=min(S.W,lo+S.p-1)
        def ranges(t):
            l=occupied.get((lo-1,t))
            r=occupied.get((hi,t))
            left=l[0]+l[2] if l else lo
            right=r[0] if r else hi
            require(lo<=left<=right<=hi,'stripe boundary')
            return left,right
        sweep(S,bits,1,set(rows),ranges,rows,holes,occupied,tiles)
    bits.finish(S.cap)
    return holes,occupied


def encode(A,B,u,v,n,grids):
    """Encode a grid witness for the geometric kernel in its native axis order.

    For an arithmetic acceptance use an empty grid list.
    """
    R=wk.reduce_pallet(A,B,u,v,n)
    if R.answer is not None:
        require(R.answer and isinstance(grids,(tuple,list)) and not grids,
                'use an empty witness only on arithmetic acceptance')
        return b''
    require(wk.check_grids(R.core,grids),'invalid core packing')
    S=Scheme.make(R.core)
    bits=Bits(S.d)
    record(S,bits,source(S,grids))
    return bytes(bits.raw)


def decode(A,B,u,v,n,raw):
    """Return the completed kernel as grids, or None on rejection.

    The empty tuple is an arithmetic acceptance. The completion can replace
    all unmarked tiles. A word must be a bytes object.
    """
    if type(raw) is not bytes:
        return None
    try:
        R=wk.reduce_pallet(A,B,u,v,n)
        if R.answer is not None:
            return () if R.answer and not raw else None
        S=Scheme.make(R.core)
        minimum,maximum=S.guard
        require(minimum<=8*len(raw) and len(raw)<=maximum,'length guard')
        require(S.b<=S.W and S.a<=S.H,'no orientation fits')
        holes,occupied=record(S,Bits(S.d,raw))
        free={(x,y) for x in range(S.W) for y in range(S.H)
              if (x,y) not in holes and (x,y) not in occupied}
        completed=stair_reader.tile(free,S.a,S.b)
        require(completed is not None,'untilable remainder')
        for rect in completed:
            reserve(S,holes,occupied,rect,False)
        require(len(occupied)+len(holes)==S.W*S.H,'uncovered area')
        result=tuple(wk.Grid(*turn(t,S.flip),1,1) for t in sorted(set(occupied.values())))
        require(len(result)==R.core.n,'incorrect tile count')
        return result
    except (ValueError,OverflowError):
        return None


def verify(A,B,u,v,n,raw):
    return decode(A,B,u,v,n,raw) is not None


def _argument(value):
    """Read decimal or an explicit 0b-prefixed binary integer."""
    return int(value, 2 if value.lower().startswith("0b") else 10)


def demo():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('A','B','u','v','n'):
        parser.add_argument(key,type=_argument)
    parser.add_argument('--hex',required=True,help='certificate as hexadecimal bytes')
    args=parser.parse_args()
    try:
        data=bytes.fromhex(args.hex)
    except ValueError:
        parser.error('invalid hexadecimal input')
    result=decode(args.A,args.B,args.u,args.v,args.n,data)
    if result is None:
        print('rejected')
    elif result:
        print('accepted',len(result),'kernel tiles')
    else:
        print('accepted by arithmetic')


if __name__=='__main__':
    demo()
