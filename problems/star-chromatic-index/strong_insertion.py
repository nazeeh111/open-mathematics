"""One-flank insertion certificate from local strong six-colorings."""
from functools import lru_cache
from itertools import combinations, permutations, product
from pilot import accepts_constraints, named_constraints

NAMES = frozenset(range(6))


def sites():
    for a,b in combinations(range(6),2):
        pairs = list(combinations(sorted(NAMES-{a,b}),2))
        for left,right in product(pairs,repeat=2):
            yield a,b,frozenset(left),frozenset(right)


def options(site, edit):
    a,b,left,right = site
    if edit:
        # Give the spoke the erased flank color; it is now clear on two levels.
        for p,keep,far in [(a,b,left),(b,a,right)]:
            for t in NAMES-{a,b}-far:
                yield p,frozenset((keep,t)),frozenset()
    else:
        for p in NAMES-{a,b}:
            stop = {c for c,far in [(a,left),(b,right)] if p in far}
            yield p,frozenset((a,b)),frozenset(stop)


def fits(l,r):
    p,a,d = l
    q,b,e = r
    return p!=q and not (q in a and p in b) and q not in d and p not in e


def verify():
    profiles = list(sites())
    base = (0,1,frozenset([2,3]))
    starts = [(*base,frozenset(pair)) for pair in [(2,3),(2,4),(4,5)]]
    plain = [list(options(s,False)) for s in profiles]
    swap = [list(options(s,True)) for s in profiles]
    full = (1<<len(profiles))-1
    @lru_cache(None)
    def thirds(p,q,edit):
        rows = swap if edit else plain
        return sum(1<<i for i,row in enumerate(rows) if any(fits(p,r) and fits(q,r) for r in row))
    def mask(l,r,edit=False):
        out = 0
        for p,q in product(l,r):
            if fits(p,q):
                out |= thirds(p,q,edit)
        return out
    counts=[]
    for start in starts:
        x = list(options(start,False))
        n=0
        for j,y in enumerate(plain):
            passed = mask(x,y)
            n += (full^passed).bit_count()
            if passed!=full:
                assert passed|mask(x,y,True)|mask(x,swap[j])|mask(options(start,True),y)==full
        counts.append(n)
    assert counts==[4865,2378,1716]
    print("Unextended rows before one edit:",counts)


def restore(edges, old, ports):
    center = 1+max([*ports,*(v for e in edges for v in e)])
    graph = edges+[(v,center) for v in ports]
    tests=named_constraints(graph)
    moves=[None]+[(i,t) for i,uv in enumerate(edges) if any(v in ports for v in uv)
                  for t in range(6) if t!=old[i]]
    for move in moves:
        trial=list(old)
        if move is not None:
            i,t=move
            trial[i]=t
        for spokes in permutations(range(6),3):
            word=trial+list(spokes)
            if accepts_constraints(tests,word):
                return graph,word
    return None


def sharp():
    edges=[(0,1),(0,2),(1,4),(2,6),(10,11),(10,12),(11,14),(12,16),
           (20,21),(20,22),(21,23),(21,24),(22,25),(22,26)]
    old=[0,1,3,3,0,1,3,3,2,4,3,5,3,5]
    _,word=restore(edges,old,[0,10,20])
    assert sum(c!=d for c,d in zip(old,word))==1


if __name__=='__main__':
    verify()
    sharp()
