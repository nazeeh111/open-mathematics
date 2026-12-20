"""Graph and sign enumeration for chords.py. Standard library only."""
from collections import Counter
from itertools import combinations

def vertices(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask -= bit

def quartics(n):
    # Sort still indistinguishable columns at each row. Each graph admits this order.
    rows=[0]*n
    def extend(i):
        if i==n:
            yield tuple(rows)
            return
        need=4-rows[i].bit_count()
        future=range(i+1,n)
        if any(rows[j].bit_count()+n-i-1 < 4 for j in future):
            return
        for chosen in combinations([j for j in future if rows[j].bit_count()<4],need):
            if any(j>i+1 and rows[j]==rows[j-1] and j-1 not in chosen for j in chosen):
                continue
            for j in chosen:
                rows[i]|=1<<j
                rows[j]|=1<<i
            yield from extend(i+1)
            for j in chosen:
                rows[i]^=1<<j
                rows[j]^=1<<i
    yield from extend(0)

def profile(rows):
    return tuple(tuple(sorted((bool(x & (1<<j)),(x & y).bit_count()) for j,y in enumerate(rows))) for x in rows)

def iso(left,right,pl,pr):
    n=len(left)
    order=sorted(range(n),key=lambda v:pl.count(pl[v]))
    mapped=[]
    def fit(k,available):
        if k==n: return True
        x=order[k]
        for y in vertices(available):
            if pl[x]!=pr[y]: continue
            if any(((left[x]>>order[i])^(right[y]>>z))&1 for i,z in enumerate(mapped)): continue
            mapped.append(y)
            if fit(k+1,available^(1<<y)): return True
            mapped.pop()
        return False
    return fit(0,(1<<n)-1)

def representatives(n):
    known={}
    for rows in quartics(n):
        p=profile(rows)
        key=tuple(sorted(p))
        group=known.setdefault(key,[])
        if any(iso(rows,r,p,q) for r,q in group): continue
        group.append((rows,p))
        yield rows

def edges(rows):
    return [(v,w) for v,x in enumerate(rows) for w in vertices(x) if v<w]

def cuts(n,E):
    # Exactly one orientation per nontrivial bipartition, vertex n-1 always absent.
    incident=[0]*n
    for i,(x,y) in enumerate(E):
        incident[x]|=1<<i
        incident[y]|=1<<i
    values=[0]*(1<<(n-1))
    for a in range(1,len(values)):
        b=a&-a
        values[a]=values[a-b]^incident[b.bit_length()-1]
        yield a,values[a]

def atom(n,cutlist):
    return n>=6 and all(c.bit_count()>=(4 if a.bit_count() in [1,n-1] else 6) for a,c in cutlist)

def cycles(rows,E):
    positions={f:1<<i for i,f in enumerate(E)}
    positions.update({(y,x):1<<i for i,(x,y) in enumerate(E)})
    def visit(start,path,mask,em):
        here=path[-1]
        if len(path)>=3 and path[1]<here and rows[here]&(1<<start):
            yield tuple(path),mask,em|positions[here,start]
        for z in vertices(rows[here] & ~mask & ~((1<<(start+1))-1)):
            yield from visit(start,path+[z],mask|(1<<z),em|positions[here,z])
    for v in range(len(rows)):
        yield from visit(v,[v],1<<v,0)

def signs(rows,E):
    # Switch a spanning tree to zero. A bit in one column denotes one assignment.
    stack=[0]
    color={0:0}
    tree=set()
    while stack:
        x=stack.pop()
        for y in vertices(rows[x]):
            if y not in color:
                color[y]=1-color[x]
                tree.add(tuple(sorted((x,y))))
                stack.append(y)
    assert len(tree)==len(rows)-1
    d=len(E)-len(tree)
    ones=(1<<(1<<d))-1
    cols=[]
    unit=k=0
    for e in E:
        if e in tree:
            cols.append(0)
        else:
            block=1<<(1<<k)
            cols.append(ones//(block+1)*block)
            x,y=e
            unit|=(1^color[x]^color[y])<<k
            k+=1
    return ones,cols,unit

def parity(mask,cols):
    total=0
    for j in vertices(mask):
        total^=cols[j]
    return total
