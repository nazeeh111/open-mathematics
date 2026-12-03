"""Two-copy consequences of two overlapping extremal five-trit marginals."""
from fractions import Fraction as F
from itertools import product
from five_trit_seed import GENERATORS, span, support, perpendicular, rref

FULL = 255
MARKED = (31,182)
ANCHOR = 65536


def index(b,t):
    return min(256*b+t, 65535-(256*b+t))


def parameters(seed):
    parent = {}
    scale = {}

    def find(x):
        if x not in parent:
            parent[x],scale[x] = x,F(1)
        if parent[x] != x:
            root,ratio = find(parent[x])
            scale[x] *= ratio
            parent[x] = root
        return parent[x],scale[x]

    def relate(x,y,ratio):
        a,f = find(x)
        b,g = find(y)
        if a == b:
            assert f == ratio*g, (x,y,ratio,f,g)
        else:
            if a == ANCHOR:
                parent[b],scale[b] = a, f/(ratio*g)
            else:
                parent[a],scale[a] = b, ratio*g/f

    masks = list(map(support,span(GENERATORS)))
    if seed:
        stabilizer,pivots = rref(GENERATORS)
        normal = perpendicular(stabilizer)
        for row,j in zip(stabilizer,pivots):
            normal = [tuple((x-v[j]*y)%3 for x,y in zip(v,row)) for v in normal]
        logical,_ = rref(normal)
        groups = [set() for _ in range(256)]
        stabilizer_words = span(stabilizer)
        for i,v in enumerate(span(logical)):
            for w in stabilizer_words:
                m = support(tuple((x+y)%3 for x,y in zip(w,v)))
                h = 255^m
                while True:
                    groups[m|h].add(i)
                    if h == 0:
                        break
                    h = (h-1)&(255^m)
        representatives = {}
        for t,group in enumerate(groups):
            h = frozenset(group)
            u = representatives.setdefault(h,t)
            n_t = sum(m&~t == 0 for m in masks)
            n_u = sum(m&~u == 0 for m in masks)
            ratio = F(n_t*3**u.bit_count(),n_u*3**t.bit_count())
            for b in range(256):
                relate(index(b,t),index(b,u),ratio)
    for t in range(256):
        if seed:
            pt = F(sum(m & ~t == 0 for m in masks),3**t.bit_count())
            relate(index(0,t),ANCHOR,pt)
        for b in range(256):
            x = index(b,t)
            if (b|t).bit_count() <= 4:
                relate(x,ANCHOR,F(1,2**b.bit_count()*3**t.bit_count()))
            for u in MARKED:
                s = t&u
                if s.bit_count() == 1:
                    relate(x,index(b,t^s),F(1,3))
                if s.bit_count() == 4:
                    relate(x,index(b,t|u),F(1,3))
                if (b|t)&~u == 0 and b.bit_count() <= 4:
                    relate(x,index(0,t),F(1,2**b.bit_count()))
    for u in MARKED:
        relate(index(u,0),ANCHOR,F(1,32))
        relate(index(0,u),ANCHOR,F(1,27))
    return [find(i) for i in range(32768)]



def verify():
    from pathlib import Path
    from split_purity import tensor
    factors = parameters(True)
    blocks = (6,16,1,8,160,64)
    words = list(product(range(4),repeat=len(blocks)))
    ids = []
    dims = []
    for w in words:
        b = sum(s for s,c in zip(blocks,w) if c&2)
        t = sum(s for s,c in zip(blocks,w) if c&1)
        ids.append(factors[index(b,t)])
        dims.append(2**b.bit_count()*3**t.bit_count())
    free = sorted({k for k,_ in ids}-{ANCHOR})
    vals = list(map(F,Path(__file__).with_suffix('.txt').read_text().split()))
    assert len(free) == len(vals) == 332
    vals = dict(zip(free,vals))
    vals[ANCHOR] = 1
    # Check whether each remaining root can meet all its dimension floors.
    lo,hi = {},{}
    for z,(k,f) in enumerate(factors):
        b,t = divmod(z,256)
        dim = 2**b.bit_count()*3**t.bit_count()
        lo[k] = max(lo.get(k,0), F(1,dim)/f, F(dim,6**8)/f)
        hi[k] = min(hi.get(k,1/f),1/f)
    assert all(lo[k] <= vals.get(k,lo[k]) <= hi[k] for k in lo)
    purities = [vals[k]*f for k,f in ids]
    for dim,p in zip(dims,purities):
        assert max(F(1,dim),F(dim,6**8)) <= p <= 1
    for mode in ('swap','ppt','support'):
        def matrix(d):
            if mode == 'swap':
                return ((1,1),(1,-1))
            if mode == 'ppt':
                return ((d,-1),(0,d*d-1))
            return ((1,0),(-1,d))
        values = purities
        for i,s in enumerate(blocks):
            left = tensor(matrix(2**s.bit_count()),matrix(3**s.bit_count()))
            step = 4**(len(blocks)-1-i)
            row = [0]*len(values)
            for j in range(len(row)):
                k = (j//step)%4
                row[j] = sum(z*values[j+(l-k)*step] for l,z in enumerate(left[k]) if z)
            values = row
        assert min(values) >= 0
        if mode == 'swap':
            assert all(x == 0 for x,w in zip(values,words) if sum(c.bit_count() for c in w)%2)
    print('332 rational parameters pass 12288 sector inequalities.')


if __name__ == '__main__':
    verify()
