"""Classify the three-site gap at every odd half-length by exact sign tests."""
import json
from two_intervals import selectors
from two_interval_rigidity import insert,expressions
from functools import lru_cache
from collections import Counter

def finite_case(k, gap):
    last_block = 4*k+1
    limit = last_block*gap
    width = 2*gap
    support, secondary = selectors(4*k*gap+1, gap)
    parts = (support & secondary, support & ~secondary)

    @lru_cache(None)
    def column(i):
        block, residue = divmod(i, gap)
        radius = min(block, last_block-block)
        return radius*width + int(block>2*k)*gap + residue

    live = {column(i) for i in range(limit+1) if support >> i & 1}
    following = [0]*(4*gap)
    layers = [[] for _ in range(2*k+1)]
    for lag in range(limit, 0, -1):
        edges = (parts[0] & (parts[0] >> lag)) | (parts[1] & (parts[1] >> lag))
        count = edges.bit_count()
        assert count % 2 == 0
        ordinary = ((edges ^ (edges << lag)) << 1) | (count//2 % 2)
        index = lag % (4*gap)
        diff = ordinary ^ following[index]
        following[index] = ordinary
        variables = diff >> 1
        local = diff & 1
        while variables:
            bit = variables & -variables
            variables ^= bit
            local ^= 1 << (1 + column(bit.bit_length()-1))
        block = lag//gap
        layers[min(block, last_block-block)].append(local)

    pivots = {}
    for layer in reversed(layers):
        for row in layer:
            if not insert(pivots, row):
                return -1, None
    affine, dimension = expressions(pivots, live, (2*k+1)*width)
    forms = [affine[column(i)] if support >> i & 1 else 0 for i in range(limit+1)]
    first_lag = [48*gap] if 48*gap <= limit else []
    for lag in dict.fromkeys(first_lag + list(range(limit,0,-1))):
        edges = (parts[0] & (parts[0] >> lag)) | (parts[1] & (parts[1] >> lag))
        weights = Counter()
        while edges:
            bit = edges & -edges
            edges ^= bit
            i = bit.bit_length()-1
            char = forms[i] ^ forms[i+lag]
            weights[char >> 1] += 1-2*(char & 1)
        constant = abs(weights.pop(0, 0))
        variation = sum(abs(x) for x in weights.values())
        if constant > variation:
            return dimension, lag
    return dimension, None


def local_rows(k,q,y=3):
    width=2*y; band=8; J=4*k+1
    s,t=selectors(4*k*y+1,y); u,v=s&t,s&~t
    out=set()
    for a in (q,J-q):
        for offset in range(y):
            h=a*y+offset
            raw=0
            for d in (h,h+4*y):
                edges=(u&(u>>d))|(v&(v>>d))
                assert edges.bit_count()%2==0
                raw ^= ((edges^(edges<<d))<<1) | (edges.bit_count()//2%2)
            result=raw&1; sources=raw>>1
            while sources:
                bit=sources&-sources; sources-=bit
                j,t=divmod(bit.bit_length()-1,y); radius=min(j,J-j)
                assert abs(radius-q)<=band
                col=(j>2*k)*y+t
                result ^= 1<<(1+(radius-q+band)*width+col)
            if result:
                out.add(result)
    return tuple(sorted(out))


def check():
    width=6; window=80; anchor=12; period=48
    base=[local_rows(32,16+r) for r in range(4)]
    for k in (20,23,36,41):
        for q in range(16,2*k-15):
            assert local_rows(k,q)==base[q%4]
    pivots={}
    for r in range(8,window-8):
        for row in base[r%4]:
            shifted=(row&1)|((row&~1)<<((r-8)*width))
            assert insert(pivots,shifted)
    forms,_=expressions(pivots,set(range(window*width)),window*width)
    good=[(i,c) for i in range(4) for c in range(width)
          if forms[(anchor+i)*width+c]==forms[(anchor+i+period)*width+c]]
    assert len(good)==14
    # Four successive anchor levels, then a translation by another four.
    bound=334
    assert 14*(2*bound-window-15)>2*(12*bound+1)
    counts=Counter(); nonempty=[]
    for k in range(1,bound):
        dimension,lag=finite_case(k,3)
        if dimension<0:
            counts['parity']+=1
        else:
            assert lag is not None
            counts['character']+=1
            nonempty.append([k,dimension,lag])
    return dict(gap=3,window=window,anchor=anchor,period=period,
                good=good,large_k_from=bound,finite=counts,signed_cases=nonempty)


if __name__=='__main__':
    print(json.dumps(check(),sort_keys=True))
