"""Generate simple subcubic contact graphs by rows."""
from itertools import combinations_with_replacement
import sys


def canonical(adj, colour=None):
    n=len(adj)
    p={}
    for v,z in enumerate(colour or list(map(len,adj))):
        p.setdefault(z,[]).append(v)
    best=None
    def visit(cells):
        nonlocal best
        while True:
            parts=[]
            for cell in cells:
                if len(cell)==1:
                    parts.append(cell)
                    continue
                rows={}
                for v in cell:
                    key=tuple(sum(w in adj[v] for w in y) for y in cells)
                    rows.setdefault(key,[]).append(v)
                parts.extend(rows[k] for k in sorted(rows))
            if len(parts)==len(cells):break
            cells=parts
        if len(cells)==n:
            order=[c[0] for c in cells]
            key=tuple(sum((order[i] in adj[order[j]])<<i for i in range(j)) for j in range(n))
            if best is None or key<best:best=key
            return
        k=min((len(c),i) for i,c in enumerate(cells) if len(c)>1)[1]
        reps=set()
        for a in cells[k]:
            # Identical open neighbourhoods give an explicit transposition.
            twins=frozenset(adj[a])
            if twins in reps:continue
            reps.add(twins)
            visit(cells[:k]+[[a],[b for b in cells[k] if b!=a]]+cells[k+1:])
    visit([p[k] for k in sorted(p)])
    return best


def graphs(n,edges,d):
    adj=[set() for _ in range(n)]
    def build(i,remaining,deg):
        if not any(remaining):
            yield canonical(adj)
            return
        if max(remaining)>len(remaining)-1:return
        cells={}
        for j in range(i+1,n):
            if remaining[j-i]:
                cells.setdefault((deg[j],frozenset(adj[j])),[]).append(j)
        cell=list(cells.values())
        def splits(left,k,sel):
            if not left:
                yield sel
                return
            if k==len(cell):return
            for a in range(min(len(cell[k]),left)+1):
                yield from splits(left-a,k+1,sel+cell[k][:a])
        for neighbours in splits(remaining[0],0,[]):
            R=remaining[1:].copy()
            for j in neighbours:
                adj[j].add(i)
                adj[i].add(j)
                R[j-i-1]-=1
            yield from build(i+1,R,deg)
            for j in neighbours:
                adj[j].remove(i)
                adj[i].remove(j)
    out=set()
    for deg in combinations_with_replacement(range(d+1),n):
        if sum(deg)==2*edges:
            r=deg[::-1]
            out.update(build(0,list(r),r))
    return sorted(out)


if __name__=='__main__':
    for t,amounts in [(4,[4]),(6,range(5,8)),(7,[8]),(8,range(6,11)),
                      (9,range(9,13)),(10,[12]),(12,[18])]:
        for e in amounts:
            block=graphs(t,e,3)
            print('R',t,e,len(block),file=sys.stderr,flush=True)
            for g in block: print('R',t,e,*g)
