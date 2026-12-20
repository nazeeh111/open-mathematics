"""A direct test of unequal order, regrouping, and the extra interval."""
from collections import Counter, deque
from itertools import combinations
from random import Random

from groups import perfect
from switches import latin


def capacities(left, right, edges):
    """Obtain a 0-1 bipartite graph with the indicated margins."""
    assert sum(left) == sum(right)
    a, b = len(left), len(right)
    graph = [set() for _ in range(a+b+2)]
    source = a+b
    sink = source+1
    cap = Counter()

    def add(i, j, x):
        graph[i].add(j)
        graph[j].add(i)
        cap[i,j] += x

    for i, d in enumerate(left):
        add(source, i, d)
    for j, d in enumerate(right):
        add(a+j, sink, d)
    for i,j in edges:
        add(i, a+j, 1)
    for _ in range(sum(left)):
        parent = {source: None}
        queue = deque([source])
        while queue:
            x = queue.popleft()
            if x == sink:
                break
            for y in graph[x]:
                if y not in parent and cap[x,y]:
                    parent[y] = x
                    queue.append(y)
        assert sink in parent
        y = sink
        while y != source:
            x = parent[y]
            cap[x,y] -= 1
            cap[y,x] += 1
            y = x
    return {(i,j) for i,j in edges if cap[i,a+j] == 0}


def fill(classes, w, k, n):
    """Factor the actual row/class incidence graph at slot k."""
    choose = [(wgt, [i for i,x in enumerate(pos) if x==k]) for wgt,pos in classes]
    assert all(len(rows) == w for _,rows in choose)
    inc = [(u,j) for j,(_,rows) in enumerate(choose) for u in rows]
    totals=[0]*n
    for u,j in inc:
        totals[u]+=choose[j][0]
    assert totals == [w]*n
    triples = []
    if w%2:
        h = (w-1)//12
        triples = [(-1,0,1)]
        for a in range(1,h+1):
            for d in (1,-1):
                triples.append((d*(h+a),d*(3*h+a),-d*(4*h+2*a)))
        triples = [tuple(x+w//2 for x in g) for g in triples]
    used = {x for g in triples for x in g}
    pairs = [(x,w-1-x) for x in range(w//2) if x not in used]
    assert sorted(x for g in triples+pairs for x in g)==list(range(w))
    T = len(triples)
    low = []
    left = [T]*n
    right = []
    for c,rows in choose:
        d = T*c//w
        d -= (d-c)%2
        assert d>=0
        low.append(d)
        right.append(c*T-w*d)
        for u in rows:
            left[u] -= d
    assert all(d>=0 and d%2==0 for d in left+right)
    # Cells with exact fractional value need no increments.
    plus = capacities([d//2 for d in left], [d//2 for d in right],
                      [(u,j) for u,j in inc if right[j]])
    counts = {}
    for u,j in inc:
        d = low[j]+2*((u,j) in plus)
        c = choose[j][0]
        assert 0<=3*d<=c
        counts[u,j] = (d,(c-3*d)//2)
    assigned = {(u,j): [] for u,j in inc}
    for band, packets in enumerate((triples,pairs)):
        total = len(packets)
        if not total:
            continue
        graph = [Counter() for _ in range(n)]
        indices = []
        for j,(c,rows) in enumerate(choose):
            label = len(indices)
            indices.extend([j]*c)
            z = 0
            for u in rows:
                for _ in range(counts[u,j][band]):
                    graph[u][label+z//total]+=1
                    z+=1
            assert z==c*total
        for packet in packets:
            for u,y in enumerate(perfect(graph)):
                assigned[u,indices[y]].extend(packet)
        assert not any(graph)
    result = []
    for j,(c,rows) in enumerate(choose):
        graph = []
        for u in rows:
            x = assigned[u,j]
            assert len(set(x))==c and 2*sum(x)==c*(w-1)
            graph.append(Counter(x))
        cols = [perfect(graph) for _ in range(c)]
        assert not any(graph)
        result.extend(dict(zip(rows,col)) for col in cols)
    return result


def anchored(t,m,r,c,rng):
    assert t==12 and m%c==r%c==0
    n = t*m+r
    # Three colors. One is fixed, two exchanged.
    classes = []
    moved = set()
    for q in range(m//c):
        for a in range(3):
            order = list(range(4))
            rng.shuffle(order)
            labels = list(range(t*m))
            # Reassign equally many rows between two nonstationary bundles.
            if q%2:
                i = 4*((a+1)%3)
                h = 1+q%c
                for z in range(h):
                    labels[i*m+z],labels[(i+1)*m+z] = labels[(i+1)*m+z],labels[i*m+z]
                moved.add((i,i+1))
            for v in range(4):
                # Multiplication by a primitive element of F4.
                mul = [0,2,3,1]
                fixed = 4*a+v
                f = []
                for i in range(t):
                    j,x = divmod(i,4)
                    if a==j:
                        f.append(4*a+(v^mul[x^v]))
                    else:
                        f.append(4*(3-a-j)+order[(x+v)%4])
                assert sorted(f)==list(range(t))
                assert [i for i in range(t) if i==f[i]]==[fixed]
                pos = [f[y//m] for y in labels]
                for z in range(r):
                    pos[fixed*m+(c*q+z)%m]=t
                pos += [fixed]*r
                assert Counter(pos)==Counter({k:(m if k<t else r) for k in range(t+1)})
                classes.append((c,pos))
    classes.append((r,[i//m for i in range(t*m)]+[t]*r))
    return verify(t,m,r,classes,moved)


def verify(t,m,r,classes,moved):
    n=t*m+r
    table = [[-1]*n for _ in range(n)]
    for k in range(t+1):
        for s,col in enumerate(fill(classes, m if k<t else r,k,n)):
            for i,x in col.items():
                assert table[i][s]==-1
                table[i][s]=k*m+x
    latin(table)
    count = 0
    for i,j in combinations(range(t*m),2):
        if i//m == j//m or (i//m,j//m) in moved:
            continue
        d = sum(abs(x-y) for x,y in zip(table[i],table[j]))
        slots = sum(a*abs(f[i]-f[j]) for a,f in classes)
        assert d==m*slots+r*(r-m) and slots%(2*(1+(m%2==0)))==0
        count+=1
    print("Latin order",n,"regrouped and inverted,",count,"cross distances checked",flush=True)



def multiple(q,m,c,amounts,rng):
    # Labels (a,x) with a in F4 and x in Z/q.
    t = 4*q
    r = sum(amounts)
    assert r%2==m%2 and (r%2==1 or c%2==0)
    assert m%c==0 and all(a%c==0 and a<=m for a in amounts)
    # Use independent relabelings of slots along the four fibers.
    perm=[]
    inv=[]
    for alpha in range(4):
        rho=list(range(q))
        rng.shuffle(rho)
        perm.append(rho)
        inv.append([rho.index(x) for x in range(q)])
    ts=rng.sample(range(q),len(amounts))
    def phi(i,z):
        j,k=divmod(i,4)
        return 4*perm[k][(inv[k][j]+z)%q]+k
    pairs=list(combinations(range(t),2))
    bad=set()
    classes=[]
    anchors_total=Counter()
    for layer in range(m//c):
        a=rng.randrange(2,q)
        for y in range(t):
            j,k=divmod(y,4)
            f=[]
            for i in range(t):
                x,h=divmod(i,4)
                f.append(4*perm[[0,2,3,1][h]^k][(a*inv[h][x]+j)%q]+([0,2,3,1][h]^k))
            assert sorted(f)==list(range(t))
            assigned=[f[i//m] for i in range(t*m)]
            aset=[]
            for ell,(step,r0) in enumerate(zip(ts,amounts)):
                anchor,=[i for i in range(t) if f[i]==phi(i,step)]
                anchors_total[ell,anchor]+=c
                aset.append(anchor)
                for z in range(r0):
                    assigned[anchor*m+(layer*c+z)%m]=t
                assigned.extend([f[anchor]]*r0)
            assert len(set(aset))==len(amounts)
            bad.update(combinations(sorted(aset),2))
            classes.append((c,assigned))
    assert set(anchors_total.values())=={m} and len(anchors_total)==t*len(ts)
    for step,r0 in zip(ts,amounts):
        classes.append((r0,[phi(i//m,step) for i in range(t*m)]+[t]*r))
    assert all(Counter(slot for c0,f in classes for slot in [f[u]]*c0)==
        Counter({i:(m if i<t else r) for i in range(t+1)}) for u in range(t*m+r))
    assert len(bad)<len(pairs)
    verify(t,m,r,classes,bad)


def paired_residues():
    # Exact fault injection: demonstrate the need for canceling m at even width.
    m=194
    assert (m+1)%(2*m)!=1
    total=0
    for m in [97,194,207]:
        mod=m*(1+(m%2==0))
        values=[]
        old=[]
        for r0 in range(mod):
            s=0
            z=0
            for k in range(mod.bit_length()):
                if r0>>k&1:
                    gap=1<<k
                    while gap>m//96:
                        gap//=2
                    s+=((m+2*gap)-(m+gap))*((1<<k)//gap)
                    while 2*gap<=min(1<<k,m//48):
                        gap*=2
                    z+=(m+gap)*((1<<k)//gap)
            values.append(s)
            old.append(z)
        fail=0
        for x in range(mod):
            for y in range(mod):
                assert (values[x]-values[y])%mod==(x-y)%mod
                total+=1
                fail+=(old[x]-old[y])%mod!=(x-y)%mod
        if m==194:
            assert fail==75272
    print(total, "paired modular identities checked",flush=True)


if __name__=='__main__':
    rnd = Random(87176)
    paired_residues()
    for q,m,c,amounts in [(5,5,5,[5,5,5]),(3,10,2,[6,4]),(3,15,5,[5,10])]:
        multiple(q,m,c,amounts,rnd)
    for m,r,c in [(15,5,5),(18,4,2),(21,7,7)]:
        anchored(12,m,r,c,rnd)
