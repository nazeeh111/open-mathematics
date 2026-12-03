"""Exact MV recognition parameterized by defects of a middle-row chain."""
from bisect import bisect_left
from dataclasses import dataclass
from itertools import groupby

from band_orders import advance, recognize, schedule
from closure import close, maekawa, problem, witness
from strip_join import hinges


@dataclass
class Plan:
    labels: str
    spine: tuple
    centers: set
    removed: set
    bands: int


def separator_relations(n, labels):
    """Directed bridges and full within-column reachability; None on a cycle."""
    out = [[] for _ in range(3*n)]
    degree = [0]*(3*n)
    vertical = [[] for _ in range(n)]
    bridges = [[] for _ in range(n-1)]
    for (a,b,_),bit in zip(hinges(3,n),labels):
        c = a%n
        if int(bit) ^ (sum(divmod(a,n))%2):
            a,b = b,a
        out[a].append(b)
        degree[b] += 1
        if a%n==b%n:
            vertical[c].append((a//n,b//n))
        else:
            bridges[c].append((a//n+3*(a%n-c),b//n+3*(b%n-c)))
    ready = [v for v,d in enumerate(degree) if not d]
    for v in ready:
        for u in out[v]:
            degree[u] -= 1
            if not degree[u]:
                ready.append(u)
    if len(ready)!=3*n:
        return None

    def closure(size, edges):
        rows = [1<<j for j in range(size)]
        for a,b in edges:
            rows[a] |= 1<<b
        for k in range(size):
            for j in range(size):
                if rows[j]>>k&1:
                    rows[j] |= rows[k]
        return [(i,j) for i in range(size) for j in range(size) if rows[i]>>j&1]

    # Eliminate one column at a time from either end. The two terminals
    # of each stored comparison lie in a separator of just three cells.
    def sweep(reverse):
        table = [None]*n
        previous = []
        for j in (reversed(range(n)) if reverse else range(n)):
            base = 0 if reverse else 3
            edges = [(a+base,b+base) for a,b in vertical[j]]
            if previous:
                edges += [(a+3-base,b+3-base) for a,b in previous]
                edges += bridges[j if reverse else j-1]
            previous = [(a-base,b-base) for a,b in closure(6,edges)
                        if base<=a<base+3 and base<=b<base+3]
            table[j] = previous
        return table

    left,right = sweep(False),sweep(True)
    return bridges,[closure(3,l+r) for l,r in zip(left,right)]


def chain(n, labels):
    """Longest physically increasing middle subsequence ordered by directed paths."""
    decomposition = separator_relations(n,labels)
    if decomposition is None:
        return None
    bridges,relations = decomposition
    length = [0]*n
    parent = [-1]*n
    incoming = [(0,-1)]*3
    for i in range(n):
        relation = relations[i]
        best = [(0,-1)]*3
        for a,b in relation:
            best[b] = max(best[b],incoming[a])
        score, parent[i] = best[1]
        length[i] = score+1
        for a,b in relation:
            if a==1:
                best[b] = max(best[b],(length[i],i))
        if i+1<n:
            incoming = [(0,-1)]*3
            for a,b in bridges[i]:
                if a<3:
                    incoming[b-3] = best[a]
    end = max(range(n),key=length.__getitem__)
    spine = []
    while end>=0:
        spine.append(end)
        end = parent[end]
    return tuple(reversed(spine))


def plan(n, labels):
    schedule(n,labels)
    if not maekawa(n,labels):
        return None
    spine = chain(n,labels)
    if spine is None:
        return None
    flipped = labels.translate(str.maketrans('01','10'))
    reverse = chain(n,flipped)
    if len(reverse)>len(spine):
        labels,spine = flipped,reverse
    seams = [[],[]]
    for (a,_,p),bit in zip(hinges(3,n),labels):
        if p>=2:
            r,c = divmod(a,n)
            seams[r].append(int(bit)^((r+c)%2))
    centers = {i for seam in seams for i in range(1,n-1)
               if seam[i-1]==seam[i]==seam[i+1]}
    missing = set(range(n)).difference(spine)
    damaged = centers | missing | {0,n-1}
    near = {j for i in damaged for j in range(max(0,i-3),min(n,i+4))}
    removed = {r*n+j for r in (0,2) for j in near} | {n+j for j in missing}
    slabs = 1+sum(b!=a+1 for a,b in zip(spine,spine[1:]))
    regions = 2*slabs+1
    return Plan(labels,spine,centers,removed,2*(9*regions+2*len(removed)))


def solve(n,labels):
    data = plan(n,labels)
    if data is None:
        return False
    if n<=24:
        edges,pairs = problem(n,labels)
        return witness(n,edges,pairs,close(n,edges,pairs)) is not None
    return recognize(n,data.labels,data.bands,6)


def certificate(n, order, data):
    """Construct band labels for any witness in the plan's chosen orientation."""
    slabs = [tuple(col for _,col in group) for _,group in
             groupby(enumerate(data.spine),lambda pair:pair[1]-pair[0])]
    return run_certificate(n,order,slabs,data.removed,data.labels,data.bands)


def run_certificate(n, order, slabs, removed, labels, bands):
    """Each slab lists physically consecutive retained columns in rank order."""
    rank = {v:i for i,v in enumerate(order)}
    limits = []
    for cols in slabs:
        limits.extend([rank[n+cols[0]],rank[n+cols[-1]]])
    # Even zones are gaps; odd zones are closed slabs (including singleton slabs).
    def zone(v):
        r = rank[v]
        z = bisect_left(limits,r)
        if z<len(limits) and limits[z]==r and z%2==0:
            z += 1
        return z

    def group(v):
        if v in removed:
            return ('exception',v)
        z = zone(v)
        if z%2:
            return ('slab',z)
        col = v%n
        even,odd = (v+1,v-1) if col%2==0 else (v-1,v+1)
        return ('gap',z,zone(even),zone(odd))

    items = [(key,list(vertices)) for key,vertices in groupby(order,key=group)]
    assert 2*len(items)<=bands
    tags = {}
    for j,(key,vertices) in enumerate(items):
        descending = False
        if key[0]!='exception':
            slab = key[1] if key[0]=='slab' else next(z for z in key[2:] if z%2)
            cols = slabs[slab//2]
            descending = (cols[0]>cols[-1]) != (key[0]=='gap')
        band = 2*j+int(descending)
        maximum = None
        for v in vertices:
            base = (-1 if descending else 1)*(v%n)
            if maximum is None or maximum<base:
                maximum,tie = base,0
            else:
                tie += 1
            assert maximum-base<=6 and tie<21
            tags[v] = band,maximum-base,tie
    state = (),frozenset()
    for c,specs in enumerate(schedule(n,labels)):
        state = advance(state,[tags[r*n+c] for r in range(3)],specs,6)
        assert state is not None
    return tags
