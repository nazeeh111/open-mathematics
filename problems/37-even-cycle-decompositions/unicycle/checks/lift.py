"""Construct and verify full layer assignments for four examples."""
if not __debug__: raise ValueError('run with assertion checking')
from audit import BITS, PAIRS, flag, path, vertex, connected, product, Counter

TREE4 = ([[1],[2],[3],[]],[(0,3),(1,2),(1,3),(2,3)])
TREE6 = ([[1,5],[2,3,4],[],[],[],[]],[(2,3),(2,3),(2,4),(3,5),(4,5),(4,5)])
SINGLE = ([[]],[(0,),(0,)])
CASES = [
    # Tree template, U port labels in template order. Last tuple prescribes
    # switches at equal positions and no restrictions on other positions.
    ([(TREE4,[1,2,3,4]),(TREE4,[6,7,8,9]),(SINGLE,[0,5])],
     {0,1},'SBS',()),
    ([(TREE6,[1,2,3,4,5,6]),(TREE4,[8,9,10,11]),(SINGLE,[0,7])],
     {0,1,2,3},'ABS',(0,)),
    ([(TREE4,[0,1,2,3]),(TREE4,[4,5,6,7]),(TREE4,[8,9,10,11])],
     set(range(2,8)),'SBB',()),
    ([(TREE6,[1,2,3,0,11,10]),(TREE6,[5,4,7,12,13,14]),(TREE6,[15,16,17,6,9,8])],
     set(range(1,10)),'AAA',(0,2)),
]

def merge(*parts):
    result = {}
    for p in parts:
        assert not result.keys() & p.keys()
        result.update(p)
    return result

def graph(blocks,shore):
    n = sum(len(ids) for _,ids in blocks)
    assert sorted(x for _,ids in blocks for x in ids)==list(range(n))
    outer = [(i,(i+1)%n) for i in range(n)]
    t = n
    roots = []
    edges = []
    data = []
    forms = []
    for (tree,ports),ids in blocks:
        roots.append(t)
        data.append((tree,ports,ids,t))
        es = [(v,k) for v,children in enumerate(tree) for k in children]
        edges.extend((t+k,t+v) for v,k in es)
        edges.extend((x,t+v) for x,ns in zip(ids,ports) for v in ns)
        if tree==[[]]:
            outer.append(tuple(ids))
            assert sum(x in shore for x in ids)==1
            t += 1
            continue
        q=z=0
        for x,ns in zip(ids,ports):
            if x in shore:
                p = path(es,*ns)
                q ^= len(p)%2
                z ^= 0 in p
        forms.append((q,z))
        t += len(tree)
    cycles = list(zip(roots,roots[1:]+roots[:1]))
    edges += cycles
    alls = edges + outer
    assert len({frozenset(e) for e in alls})==len(alls)
    assert all(a!=b for a,b in alls)
    assert Counter(v for e in alls for v in e)=={v:4 for v in range(t)}
    assert all((a+b)%2==1 for a,b in outer)
    adj = [0]*t
    for a,b in alls:
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    U = (1<<n)-1
    T = ((1<<t)-1)^U
    Y = sum(1<<x for x in shore)
    assert 0 < Y < U and connected(adj,Y) and connected(adj,U^Y)
    assert all(connected(adj,U^(1<<v)) for v in range(n))
    assert connected(adj,T) and sum(a>=n and b>=n for a,b in alls)==t-n
    assert (forms[0][0]^forms[0][1])==1
    if len(forms)==3:
        assert (forms[1][0]^forms[2][0])==1
    return n,t,data,outer,edges,cycles,forms

def inputs(tree,ports,ids,t,shore):
    # For every layer and bit that can actually arrive on a branch, retain
    # one concrete assignment satisfying all vertices strictly below it.
    inc = [[] for _ in tree]
    for x,ns in zip(ids,ports):
        for v in ns:
            inc[v].append({(j,(x%2)^(j*(x in shore))):{(x,t+v):j} for j in BITS})
    for v in reversed(range(1,len(tree))):
        parent = next(w for w,cs in enumerate(tree) if v in cs)
        choices = {}
        for j,b in PAIRS:
            for states in product(*inc[v]):
                if vertex([*states,(j,b)]):
                    choices[j,b^1] = merge(*(x[s] for x,s in zip(inc[v],states)),
                                            {(t+v,t+parent):j})
                    break
        inc[parent].append(choices)
    assert len(inc[0])==2
    return inc[0]

def pairs(choices):
    return [p for p in PAIRS if all((j,p[j]) in choices for j in BITS)]

def endpoint_options(data,shore,kind):
    left,right = inputs(*data,shore)
    options = {}
    for a,b in product(pairs(left),pairs(right)):
        k = ('A','S','B')[sum(u!=v for u,v in zip(a,b))]
        options.setdefault(k,(a,b))
    if kind in 'AB':
        assert set(options)=={kind}
    a,b = options[kind]
    return (a,b),[{(j,p[j]):choices[j,p[j]] for j in BITS}
                  for p,choices in zip((a,b),(left,right))]

def route(data,cycles,shore,kinds,changes):
    table = []
    labels = []
    for pos,(d,e,k) in enumerate(zip(data,cycles,kinds)):
        (a,b),inp = endpoint_options(d,shore,k)
        labels.append((a,b))
        possibilities = {}
        for start,(layer,bit) in product(PAIRS, repeat=2):
            if k=='A' and ((start[0]!=layer)!=(pos in changes)):
                continue
            for u,v in product(*inp):
                if vertex([start,(layer,bit^1),u,v]):
                    possibilities[start,(layer,bit)] = merge(inp[0][u],inp[1][v],{e:layer})
                    break
        table.append(possibilities)
    for states in product(PAIRS, repeat=len(data)):
        steps = list(zip(states,states[1:]+states[:1]))
        if all(step in rel for step,rel in zip(steps,table)):
            return merge(*(rel[step] for step,rel in zip(steps,table))),labels,states
    return None

def fill(n,outer,partial,shore):
    odd = {v for v in range(n) if sum(j for (x,_),j in partial.items() if x==v)%2}
    assert len(odd)%2==len(odd & shore)%2==0
    color = dict.fromkeys(outer,0)
    for side in (shore,set(range(n))-shore):
        src = min(side)
        seq = [src]
        parent = {}
        for v in seq:
            for e in outer:
                if v not in e:
                    continue
                w = sum(e)-v
                if w in side and w not in seq:
                    parent[w] = (v,e)
                    seq.append(w)
        assert set(seq)==side
        for v in seq[:0:-1]:
            if v in odd:
                w,e = parent[v]
                color[e] = 1
                odd ^= {v,w}
    assert not odd
    return merge(partial,color)

def check(t,all_edges,solution):
    assert set(solution)==set(all_edges)
    for j in BITS:
        adj = [[] for _ in range(t)]
        for (u,v),color in solution.items():
            if j==color:
                adj[u].append(v)
                adj[v].append(u)
        assert all(len(neighbors)%2==0 for neighbors in adj)
        side = {}
        for root in range(t):
            if root in side:
                continue
            side[root] = 0
            queue = [root]
            for v in queue:
                for w in adj[v]:
                    if w not in side:
                        side[w] = 1^side[v]
                        queue.append(w)
                    assert side[w]!=side[v]

for blocks,shore,kinds,changes in CASES:
    n,t,data,outer,edges,cycles,forms = graph(blocks,shore)
    assert route(data,cycles,set(),'BBB',()) is None
    partial,labels,states = route(data,cycles,shore,kinds,changes)
    assert set(partial)==set(edges)
    full = fill(n,outer,partial,shore)
    check(t,outer+edges,full)
    print('order',t,'positions',kinds,'forms (q,z)',forms,
          'cycle arrivals',states,'layer sizes',[list(full.values()).count(j) for j in BITS])
    print('layer bits in outer+edges order',''.join(str(full[e]) for e in outer+edges))
