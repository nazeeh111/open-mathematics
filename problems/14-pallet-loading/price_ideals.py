"""Random-access order ideals for the approximate placement-table theorem.

A height is a count in [0,depth]. Heights are nonincreasing along both
indices. Encode takes the dimensions and a callable on zero-based indices.
Query assumes a code produced by encode. This storage format carries no
assertion that an approximate table is itself a feasible price.
"""
from typing import NamedTuple


def _boundary(n,inside):
    """Size of an initial segment of range(n), using only membership."""
    lo,hi = 0,n
    while lo<hi:
        k = (lo+hi)//2
        if inside(k):
            lo = k+1
        else:
            hi = k
    return lo


class Layout(NamedTuple):
    dims: tuple[int,int,int]
    order: tuple[int,int,int]
    X: int
    Y: int
    Z: int
    low: int
    word: int
    blocks: int

    @property
    def stride(self):
        return self.Y*self.low+2*self.blocks*self.word

    @property
    def bits(self):
        return self.X*self.stride


def layout(dims):
    dims = tuple(dims)
    if len(dims)!=3 or any(type(n) is not int or n<=0 for n in dims):
        raise ValueError('three positive dimensions required')
    order = tuple(sorted(range(3),key=dims.__getitem__))
    X,Y,Z = (dims[k] for k in order)
    low,word = (Z//Y).bit_length(),(2*Y).bit_length()
    return Layout(dims,order,X,Y,Z,low,word,(2*Y+word-1)//word)


def _store(buf,bit,width,v):
    for at in range(bit,bit+width):
        if v&1:
            buf[at//8] |= 1 << (at%8)
        v >>= 1
    if v:
        raise ArithmeticError('number does not fit')


def _read(buf,bit,width):
    return sum(((buf[q//8]>>(q%8))&1)<<(q-bit) for q in range(bit,bit+width))


def encode(dims,height):
    """Encode a given order ideal. Loops over the two shorter dimensions."""
    L = layout(dims)
    buf = bytearray((L.bits+7)//8)
    for i in range(L.X):
        start = i*L.stride
        high = start+L.low*L.Y
        directory = high+L.blocks*L.word
        previous = -1
        for j in range(L.Y):
            def inside(k):
                a = [0]*3
                for d,v in zip(L.order,(i,L.Y-1-j,k)):
                    a[d] = v
                value = height(a[0],a[1])
                if type(value) is not int or not 0<=value<=L.dims[2]:
                    raise ValueError('invalid height')
                return a[2]<value

            h = _boundary(L.Z,inside)
            if h<previous:
                raise ValueError('input is not an ideal')
            previous = h
            _store(buf,start+j*L.low,L.low,h% (1<<L.low))
            _store(buf,high+j+(h>>L.low),1,1)
        count = 0
        for b in range(L.blocks):
            count += _read(buf,high+b*L.word,L.word).bit_count()
            _store(buf,directory+b*L.word,L.word,count)
        if count!=L.Y:
            raise ArithmeticError('incorrect unary length')
    return bytes(buf)


def _height(L,buf,i,j):
    """Query after sorting the axes. The unary array uses reversed j."""
    j = L.Y-1-j
    start = i*L.stride
    high = start+L.low*L.Y
    directory = high+L.blocks*L.word

    def count(k):
        return _read(buf,directory+k*L.word,L.word)

    block = _boundary(L.blocks,lambda k:count(k)<=j)
    if block==L.blocks:
        raise ValueError('missing unary entry')
    remaining = j-count(block-1) if block else j
    for pos in range(block*L.word,(block+1)*L.word):
        if _read(buf,high+pos,1):
            if remaining==0:
                return ((pos-j)<<L.low)+_read(buf,start+j*L.low,L.low)
            remaining -= 1
    raise ValueError('inconsistent directory')


def query(dims,buf,i,j):
    """Query one original height by random bit access, without expanding."""
    L = layout(dims)
    if len(buf)!=(L.bits+7)//8:
        raise ValueError('incorrect buffer length')
    x,y,z = L.dims
    if type(i) is not int or type(j) is not int or not (0<=i<x and 0<=j<y):
        raise ValueError('point outside array')
    if L.order[2]==2:
        row,col = (i,j) if L.order[0]==0 else (j,i)
        return _height(L,buf,row,col)

    def inside(k):
        q = i,j,k
        row,col,r = (q[a] for a in L.order)
        return r<_height(L,buf,row,col)

    return _boundary(z,inside)
