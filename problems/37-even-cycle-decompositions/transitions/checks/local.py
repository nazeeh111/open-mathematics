"""Independent, bounded checks on two quartic graphs containing triangles at r."""
from functools import lru_cache
from itertools import combinations

def check(n, raw):
    r = n-1
    edges = sorted({tuple(sorted(e)) for e in raw},key=lambda e: r not in e)
    assert len(edges)==2*n
    adjacent=[[] for _ in range(n)]
    for i,(a,b) in enumerate(edges):
        adjacent[a].append((b,i))
        adjacent[b].append((a,i))
    assert all(len(row)==4 for row in adjacent)
    def bdy(mask):
        return sum(((mask>>a)^(mask>>b))&1 for a,b in edges)
    assert min(bdy(mask) for mask in range(1<<r) if 2<=mask.bit_count()<=n-2)>=6
    triangles=[c for c in combinations(range(n),3)
               if all(e in edges for e in combinations(c,2))]
    assert triangles and all(r in c for c in triangles)

    # Choose representative weights zero on a spanning tree of J.
    seen={0}
    tree=set()
    for _ in range(n-2):
        j,i=next((j,i) for v in seen for j,i in adjacent[v] if j!=r and j not in seen)
        seen.add(j)
        tree.add(i)
    free=[i for i in range(4,len(edges)) if i not in tree]
    assert len(free)==n-2
    num=1<<len(free)
    allw=(1<<num)-1
    unit=0
    # Weight one on all edges, switched to zero on the tree.
    color={0:0}
    while len(color)<n-1:
        j,v=next((j,v) for v in color for j,i in adjacent[v] if i in tree and j not in color)
        color[j]=color[v]^1
    for k,i in enumerate(free):
        a,b=edges[i]
        unit|=(color[a]^color[b]^1)<<k

    @lru_cache(None)
    def permitted(mask):
        return sum(1<<w for w in range(num) if (mask&w).bit_count()%2==0)
    covering=[[] for _ in edges]
    def extend(start,v,used,mask):
        for j,i in adjacent[v]:
            if j<start or mask>>i&1: continue
            new=mask|1<<i
            if j==start:
                if used.bit_count()<3: continue
                low=(new&-new).bit_length()-1
                covering[low].append(new)
            elif not (used>>j&1):
                extend(start,j,used|1<<j,new)
    for v in range(n):
        extend(v,v,1<<v,0)
    covering=[set(cs) for cs in covering]
    @lru_cache(None)
    def solve(mask):
        if not mask: return allw
        possible=0
        for c in covering[(mask&-mask).bit_length()-1]:
            if c&mask!=c: continue
            w=allw if c&15 else permitted(sum(((c>>i)&1)<<k for k,i in enumerate(free)))
            possible|=w&solve(mask^c)
            if possible==allw: break
        return possible
    pairs=[0,0,0]
    for c in covering[0]:
        p=(c&14).bit_length()-2
        pairs[p]|=solve(((1<<(2*n))-1)^c)
    histogram=[0]*4
    for w in range(num):
        histogram[sum((p>>w)&1 for p in pairs)]+=1
    print(n,'triangles',triangles,'weight classes by pairing count',histogram,
          'unit pairings',sum((p>>unit)&1 for p in pairs))
    assert not any(histogram[:2 if n%2 else 3])

    if n%2:
        # Compute L by enumerating even subgraphs up to global complement.
        # Vanishing at a specified vertex means all its four bits agree.
        chains={0:[0]}
        for i,(a,b) in enumerate(edges[1:],start=1):
            new={}
            for v,rows in chains.items():
                new[v]=rows[:]
            for v,rows in chains.items():
                new.setdefault(v^(1<<a)^(1<<b),[]).extend(row|(1<<i) for row in rows)
            chains=new
        supports=[sum(1<<v for v,row in enumerate(adjacent)
                      if len({(mask>>i)&1 for _,i in row})==2) for mask in chains[0] if mask]
        assert len(supports)==(1<<n)-1
        counts=[[0,0],[0,0]]
        for sites in combinations(range(n),n//2):
            I=sum(1<<v for v in sites)
            kernel=[s for s in supports if s&I==0]
            if len(kernel)==1: counts[int(r in sites)][kernel[0].bit_count()%2]+=1
        print(n,'independent sets by r absent/present, kernel even/odd',counts)
        if sum(row[0] for row in counts): assert all((p>>unit)&1 for p in pairs)

check(9,[(i,j) for i in range(4) for j in range(4,8) if (i,j) not in {(0,4),(1,5)}]+[(i,8) for i in (0,1,4,5)])
check(12,[(i+b,(i+1)%5+b) for i in range(5) for b in (0,5)]+[(i,i+5) for i in range(5)]+[(i,10) for i in (0,2,6,8)]+[(1,9)]+[(i,11) for i in (3,4,5,7)])
