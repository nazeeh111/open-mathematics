"""Independent interval decision using all supporting triples and all disjoint cap walks."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json,sys
from search import Geometry

def check(path):
    data=json.loads(Path(path).read_text())
    points=data['vertices']
    n=len(points)
    geo=Geometry(points)
    faces=list(combinations(range(n),3))
    face_masks={sum(1<<i for i in f):f for f in faces}
    splits={}
    for m,f in face_masks.items():
        pos=neg=0
        for v in range(n):
            side=geo.side(f,v)
            if side>0:
                pos|=1<<v
            elif side<0:
                neg|=1<<v
            else:
                assert m&(1<<v)
        splits[m]=pos,neg
    @lru_cache(None)
    def hull(remaining):
        return {m for m,(p,q) in splits.items() if m&remaining==m and (not p&remaining or not q&remaining)}
    @lru_cache(None)
    def decompositions(remaining,v):
        sub=remaining^v
        cap=hull(sub)-hull(remaining)
        neighbors={a:{b for b in cap if (a&b).bit_count()==2} for a in cap}
        def allwalks(closed,sequence):
            yield closed,sequence
            for next_ in neighbors[sequence[-1]]-closed:
                yield from allwalks(closed|{next_},(*sequence,next_))
        walks=[(frozenset(),())]+[(frozenset(covered),path) for a in cap for covered,path in allwalks({a},(a,))]
        by_cells={}
        for covered,path in walks:
            by_cells.setdefault(covered,[]).append(path)
        two_ends=[]
        for covered,first in walks:
            for second in by_cells.get(frozenset(cap-covered),[]):
                two_ends.append((first,second))
        return two_ends
    @lru_cache(None)
    def visit(remaining,lp,rp):
        if remaining.bit_count()==4:
            return True
        for vertex in range(n):
            v=1<<vertex
            if not v&remaining:
                continue
            for left,right in decompositions(remaining,v):
                child_ports=[]
                for port,walk in ((lp,left),(rp,right)):
                    if not walk:
                        if port&v:
                            break
                        child_ports.append(port)
                    else:
                        outer=walk[0]|v
                        if port and port&outer!=port:
                            break
                        child_ports.append(walk[-1])
                else:
                    if visit(remaining^v,*child_ports):
                        return True
        return False
    full=(1<<n)-1
    assert hull(full)=={sum(1<<v for v in f) for f in data['facets']}
    answer=visit(full,0,0)
    print(path,answer,visit.cache_info(),flush=True)
if __name__ == "__main__":
    for path in sys.argv[1:]:
        check(path)
