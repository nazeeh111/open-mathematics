"""Independent path count by intervals, for the two six-vertex boundaries."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

def example(depth=4):
    # Local rotations. Each tuple is (root out-neighbor offset mask, internal step).
    top=((3,1),(3,-1));bottom=((1,1),(1,-1));middle=((1,1),)
    specs=[(top,2)]+[(middle,0)]*depth+[(bottom,3)]
    blocks=[];g=[2,4,1];start=3
    for triples,cross in specs:
        block=tuple(range(start,start+3*len(triples)))
        blocks.append(block);g.extend([0]*len(block))
        for earlier in range(3,start):
            for w in block:g[earlier]|=1<<w
        for h,(mask,direction) in enumerate(triples):
            for r in range(3):
                v=start+3*h+r
                g[v]|=1<<(start+3*h+(r+direction)%3)
                for i in range(3):
                    if mask>>((r-i)%3)&1:g[i]|=1<<v
                    else:g[v]|=1<<i
        if len(triples)==2:
            for i in range(3):
                for j in range(3):
                    u=start+i;v=start+3+j
                    if cross>>((j-i)%3)&1:g[u]|=1<<v
                    else:g[v]|=1<<u
        start+=len(block)
    return g,blocks

g,blocks=example()
def arc(u,v):return bool(g[u]>>v&1)

@lru_cache(None)
def intervals(s,t):
    # Each nonempty exterior path has a first and last visited block.
    result=[None] if s<3 and t<3 and arc(s,t) else []
    for a,first in enumerate(blocks):
        if s>=3 and s not in first:continue
        for b in range(a,len(blocks)):
            if t>=3 and t not in blocks[b]:continue
            result.append((a,b))
    return result

@lru_cache(None)
def words(h):
    w=[]
    for k in range(1,len(blocks[h])+1):
        for path in permutations(blocks[h],k):
            if all(arc(a,b) for a,b in zip(path,path[1:])):
                w.append((path[0],path[-1],sum(1<<i for i in path)))
    return w

@lru_cache(None)
def allowed(h,s,t,optional):
    opts=Counter({0:1}) if optional else Counter()
    for a,b,used in words(h):
        if s>=0 and (not arc(s,a) if s<3 else s!=a):continue
        if t>=0 and (not arc(b,t) if t<3 else t!=b):continue
        opts[used]+=1
    return opts

@lru_cache(None)
def assignments(h,requirements):
    ways={0:1}
    for s,t,optional in requirements:
        update=Counter()
        for mask,count in allowed(h,s,t,optional).items():
            for prev,num in ways.items():
                if not mask&prev:update[mask|prev]+=count*num
        ways=update
    return sum(ways.values())

def per_template(pairs):
    total=0
    for choices in product(*(intervals(s,t) for s,t in pairs)):
        val=1
        for h in range(len(blocks)):
            req=[]
            for (s,t),bounds in zip(pairs,choices):
                if bounds is None:continue
                first,last=bounds
                if first<=h<=last:
                    req.append((s if h==first else -1,t if h==last else -1, first<h<last))
            val*=assignments(h,tuple(sorted(req)))
            if not val:break
        total+=val
    return total

def paths(u,v):
    middle=[i for i in range(3) if i!=u and i!=v]
    total=0
    for k in range(len(middle)+1):
        for seq in permutations(middle,k):
            checkpoints=(u,*seq,v)
            total+=per_template(tuple(zip(checkpoints,checkpoints[1:])))
    return total

def delta(u,v):
    assert arc(u,v)
    return paths(u,v)-1-paths(v,u)

if __name__=='__main__':
    print('rows',*g,flush=True)
    # Root each mixed cycle at its least main vertex. Exterior-only cycles
    # remain inside one block because cross-block arcs point forward.
    total=0
    for block in blocks:
        for k in range(3,len(block)+1):
            for w in permutations(block,k):
                if w[0]==min(w) and all(arc(a,b) for a,b in zip(w,w[1:]+w[:1])):total+=1
    for size in (1,2,3):
        for group in combinations(range(3),size):
            for order in permutations(group[1:]):
                w=(group[0],*order)
                total+=per_template(tuple(zip(w,w[1:]+w[:1])))
    print('base cycles',total,flush=True)
    for u,v in [(0,1),(0,3),(0,4),(0,6),(0,7)]:
        print('arc',u,v,'change',delta(u,v),flush=True)
