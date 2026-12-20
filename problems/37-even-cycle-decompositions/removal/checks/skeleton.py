"""Finite checks independent of the general proof. Supply family.tex on stdin."""
import collections
import hashlib
import itertools
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
source = sys.stdin.buffer.read()
print('source digest', hashlib.sha256(source).hexdigest())
tex = source.decode()

def edge(u, v):
    assert u != v
    return tuple(sorted((u, v)))

def circle(vertices):
    return [edge(x, y) for x,y in zip(vertices, vertices[1:]+vertices[:1])]

def path_edges(vertices):
    return [edge(x, y) for x,y in zip(vertices, vertices[1:])]

J = range(5)
D = (0,1,4,6)
def pentagons():
    return ([edge('a'+str(j), 'a'+str((j+1)%5)) for j in J] +
            [edge('b'+str(j), 'b'+str((j+2)%5)) for j in J])
assert sorted(edge(int(x[1]),int(y[1])) for x,y in pentagons()) == list(itertools.combinations(J,2))

# Enumerate the partitions into circuits for all local transition choices on K5.
# A zero or one at j pairs the two +/-1 ends with +/-2 ends via the two
# possible bijections. A two pairs like types. The latter is only a control.
def circuits(choices):
    successor = {}
    for j,c in enumerate(choices):
        left,right,up,down = ((j+d)%5 for d in (-1,1,-2,2))
        for x,y in [((left,up),(right,down)), ((left,down),(right,up)), ((left,right),(up,down))][c]:
            successor[x,j] = y
            successor[y,j] = x
    free = set(itertools.combinations(J,2))
    output = []
    while free:
        start = min(free)
        u,v = start
        vertices = []
        while True:
            free.remove(edge(u,v))
            vertices.append(u)
            u,v = v,successor[u,v]
            if (u,v) == start:
                break
        output.append(vertices)
    return output

stats = collections.Counter()
simple = collections.Counter()
for choices in itertools.product(range(3), repeat=5):
    parts = circuits(choices)
    lengths = tuple(sorted(map(len,parts)))
    stats[choices.count(2), lengths] += 1
    if all(len(set(c)) == len(c) for c in parts):
        simple[choices.count(2), lengths] += 1
        assert 2 in choices
print('all alternating forced:', {k:v for (n,k),v in stats.items() if n==0})
print('simple covers by #relaxed columns, lengths:',dict(simple))
assert sum(v for (n,_),v in stats.items() if n==0)==32
assert any(n==1 for n,_ in simple)

# Enumerate every nontrivial split of the two weighted pentagons with and
# without intermediate z vertices. Require a0 on one side to remove symmetry.
def cuts(via_z):
    edges = list(pentagons())
    for j in J:
        a,b,z = (t+str(j) for t in 'abz')
        edges.extend(2*([edge(a,z),edge(z,b)] if via_z else [edge(a,b)]))
    vertices = sorted(set(itertools.chain.from_iterable(edges)))
    assert vertices[0]=='a0'
    masks = [(1<<vertices.index(x)) | (1<<vertices.index(y)) for x,y in edges]
    hist = collections.Counter()
    for subset in range(1,(1<<len(vertices))-1,2):
        cost = sum(0 < subset & e < e for e in masks)
        assert cost >= 4
        if cost != 4:
            continue
        left = {v for i,v in enumerate(vertices) if subset & (1<<i)}
        right = set(vertices)-left
        small = min((left,right),key=len)
        hist[len(small)] += 1
        if via_z and len(small) > 1:
            assert all(any(v.startswith('z') for v in side) for side in (left,right))
    print('old vertices, total cuts, size-4 cuts by smaller side:', len(vertices), (1<<(len(vertices)-1))-1, dict(hist))
cuts(False)
cuts(True)

# Check internal Q at the first prime. For each subset of the P's find all
# subsets of the L's costing <=4 by branching on L membership with pruning.
def base_cuts(p):
    diffs = collections.Counter((x-y)%p for x in D for y in D if x!=y)
    assert len(diffs)==12
    neighbors = [sum(1<<((j-d)%p) for d in D) for j in range(p)]
    counts = collections.Counter()
    for points in range(1<<p):
        degree = [(points & mask).bit_count() for mask in neighbors]
        def examine(j, size, cost):
            if cost > 4:
                return
            if j == p:
                counts[cost,min(size,2*p-size)] += 1
                return
            examine(j+1, size, cost+degree[j])
            examine(j+1, size+1, cost+4-degree[j])
        examine(0, points.bit_count(), 0)
    print('Q', p, 'ordered shores by (cost,size of smaller side):',dict(counts))
    assert counts == {(0,0):2,(4,1):4*p}
base_cuts(13)
assert len({(x-y)%12 for x in D for y in D if x!=y}) < 12

# Parse the actual route, three paths and five listed cycles from the source.
def short_names(row):
    return [name+idx for name,idx in re.findall(r'([abms])(?:_(\d))?',row)]
C = short_names(next(x for x in tex.splitlines() if x.strip().startswith('C=m_0')))
assert C[0]==C[-1]
C = C[:-1]
assert len(C)==6 and set(C)=={'s'}|{'m'+str(j) for j in J}
paths = [re.findall(r'[abm]|[PL]_-?\d+', row.split('&')[0].replace('{','').replace('}','')) for row in tex.splitlines() if r'&\text{of length' in row]
cycles = [short_names(row) for row in tex.splitlines() if row.strip().startswith(('a_0,','a_1,','a_3,'))]
print('parsed C and internal paths:', C,paths)
print('parsed cycles:',cycles)
assert [len(p)-1 for p in paths] == [2,6,5]
internal = [w for route in paths for w in route[1:-1]]
assert len(set(internal)) == len(internal)
top = list(pentagons())
top.remove(edge('a0','a1'))
top.extend([edge('a0','s'),edge('s','a1')])
top.extend(circle(C))
for j in J:
    top.extend(circle([name+str(j) for name in 'abm']))
assert len(top)==len(set(top))==32
assert all(len(set(c))==len(c) for c in cycles)
assert collections.Counter(top)==collections.Counter(e for c in cycles for e in circle(c))

def expand(p):
    # Generate the split base and insert m as prescribed, then check the
    # displayed routes against these allowed edges in a single column.
    def local(name):
        if name[0] in 'PL':
            return name[0]+str(int(name[2:])%p)
        return name
    graph = set()
    for i,d in itertools.product(range(p), D):
        x = 'P'+str(i) if i else ('a' if d in (0,1) else 'b')
        y = 'L'+str((i+d)%p)
        if i==p-1 and d==1:
            graph.update([edge(x,'m'),edge('m',y)])
        else:
            graph.add(edge(x,y))
    assert len(graph)==4*p+1
    routes = {}
    used = []
    for path in paths:
        route = list(map(local,path))
        used.extend(path_edges(route))
        for j in J:
            full = [w+str(j) if w in ('a','b','m') else w+'@'+str(j) for w in route]
            routes[full[0],full[-1]] = full
            routes[full[-1],full[0]] = full[::-1]
    assert len(used)==len(set(used))==13 and set(used)<=graph
    leftover = graph-set(used)
    assert all({u[0],v[0]}=={'P','L'} for u,v in leftover)
    assert all(k%2==0 for k in collections.Counter(itertools.chain.from_iterable(leftover)).values())
    lengths = []
    expanded_edges = []
    for c in cycles:
        expanded = []
        for u,v in zip(c, c[1:]+c[:1]):
            expanded.extend(routes.get((u,v), [u,v])[:-1])
        assert len(expanded)==len(set(expanded))
        expanded_edges.extend(circle(expanded))
        lengths.append(len(expanded))
    assert lengths==[16,20,14,6,26]
    assert len(set(expanded_edges))==len(expanded_edges)==82
    assert len(expanded_edges)+5*len(leftover)==2*(10*p+11)
    print('p, expanded lengths, leftover edge count per column:',p,lengths,len(leftover))
for p in (13,17,19,23,103):
    expand(p)

# C placements. Endpoints of the matching subdivided in H lie in disjoint
# cores, except for a0 and a1. Each a_i is adjacent to L0 in column i.
unsafe = {edge('s','m0'),edge('s','m1')}
safe = []
for order in itertools.permutations('m'+str(j) for j in J):
    if order[0] < order[-1] and not unsafe.intersection(circle(('s',)+order)):
        safe.append(order)
assert len(safe)==18 and not unsafe.intersection(circle(C))
assert unsafe.intersection(circle(['s','m0','m2','m3','m4','m1']))==unsafe
print('valid C placements out of 60:', len(safe))
