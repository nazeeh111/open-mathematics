"""Verify the rank criterion on 35 vertices using binary row operations."""
if not __debug__:
    raise ValueError("Run with assertion checks enabled")
n = 35
V = set(range(n))
E = sorted({tuple(sorted((v, (v + step) % n)))
            for v in V for step in (1, (5,17,5,26,22)[v % 5])})
assert len(E) == 70 and all(a < b for a,b in E)
adj = [set() for _ in V]
for u,v in E:
    adj[u].add(v)
    adj[v].add(u)
assert all(len(row) == 4 for row in adj)
C = set(range(6))
B = V - C
def edge_mask(predicate):
    return sum(1 << i for i,(a,b) in enumerate(E) if predicate(a,b))
cycle = edge_mask(lambda a,b: {a,b} <= C)
all_edges = (1 << len(E)) - 1
assert all(len(adj[v] & C) == 2 for v in C)
assert all(len(adj[v] & C) <= 1 for v in B)
def girth_test(path):
    v = path[-1]
    if 3 <= len(path):
        assert path[0] not in adj[v]
    if len(path) < 5:
        for u in adj[v] - set(path):
            girth_test(path + [u])
for v in V:
    girth_test([v])
def connected(S):
    seen = set()
    todo = [min(S)]
    while todo:
        v = todo.pop()
        seen.add(v)
        todo.extend((adj[v] & S) - seen)
    return seen == S
assert connected(B) and all(connected(B - {v}) for v in B)

# On a cut with cycles on both sides, some connected cyclic component
# on the smaller side has size 6..17 and boundary no larger than the cut.
# Search all connected sets of that size with boundary below 12. Each
# branch includes or excludes the next frontier vertex. Track the part
# of the boundary already forced to meet excluded vertices.
calls = 0
def search(A, excluded, frontier, forced):
    global calls
    calls += 1
    if forced >= 12 or len(A) > 17:
        return
    # Keep every frontier vertex outside, then take the largest possible
    # savings from moving at most 17-len(A) into A. This lower bound
    # ignores any new edges from those moved vertices to undecided ones.
    boundary = sum(len(adj[v] - A) for v in A)
    if len(A) >= 6:
        assert boundary >= 12, sorted(A)
    gains = sorted((max(0,len(adj[v] & A) - len(adj[v] & excluded))
                    for v in frontier), reverse=True)
    if boundary - sum(gains[:17-len(A)]) >= 12:
        return
    if not frontier or len(A) == 17:
        return
    v = max(sorted(frontier), key=lambda w:len(adj[w] & A))
    search(A | {v}, excluded, (frontier | adj[v]) - excluded - A - {v},
           forced + len(adj[v] & excluded))
    search(A, excluded | {v}, frontier - {v}, forced + len(adj[v] & A))
for v in V:
    excluded = set(range(v))
    search({v}, excluded, adj[v] - excluded, len(adj[v] & excluded))
print("35 vertices, 70 edges, girth 6, J 2-connected, cyclic cut minimum 12.", calls, "branches")

def reduce_row(space, x):
    while x:
        p = x.bit_length() - 1
        if p not in space:
            break
        x ^= space[p]
    return x
def insert(space, x):
    x = reduce_row(space,x)
    if x:
        space[x.bit_length()-1] = x
        return True
    return False
def pairs(v, emask):
    incident = [1 << i for i,e in enumerate(E) if v in e]
    return [(incident[0] ^ incident[i]) & emask for i in (1,2)]
Jedges = edge_mask(lambda a,b: {a,b} <= B)
inc = [edge_mask(lambda a,b: v in (a,b)) for v in range(n)]
base = {}
for v in B:
    insert(base, inc[v] & Jedges)
assert Jedges.bit_count() - len(base) == 24
X = {8,10,11,12,14,16,18,19,20,24,26,27}
for v in sorted(X):
    for row in pairs(v,Jedges):
        assert insert(base,row)
assert len(base) == Jedges.bit_count() == 52
print("dim W = 24, independent sites", sorted(X))
D = X | C
cross = edge_mask(lambda a,b: (a in D) != (b in D))

# For an even set x, summing the local forms over D is the dot
# product with x restricted to the edges across D. Thus admissible
# weights are realizable if this image plus cuts spans all of them.
# Track an actual even set realizing each vector in that span.
def paired_insert(space, x, witness):
    while x:
        p = x.bit_length() - 1
        if p not in space:
            space[p] = (x,witness)
            return
        y,other = space[p]
        x ^= y
        witness ^= other
def solve(space, x):
    witness = 0
    while x:
        y,other = space[x.bit_length()-1]
        x ^= y
        witness ^= other
    return witness
def parity(x):
    return x.bit_count() % 2
def admissible(w):
    return parity(w) == parity(w & cycle) == 0
def even(x):
    return all(parity(x & row) == 0 for row in inc)
image = {}
for row in inc:
    paired_insert(image,row,0)
assert len(image) == 34
forest = {}
for i,(a,b) in enumerate(E):
    endpoints = (1 << a) ^ (1 << b)
    x = 1 << i
    while endpoints:
        p = endpoints.bit_length()-1
        if p not in forest:
            forest[p] = (endpoints,x)
            break
        other,y = forest[p]
        x ^= y
        endpoints ^= other
    if not endpoints:
        assert even(x)
        paired_insert(image,x & cross,x)
assert len(image) == 68 and all(admissible(w) for w,x in image.values())
def balanced(w, part):
    signed = [[] for _ in V]
    for i,(a,b) in enumerate(E):
        if (part >> i) & 1:
            signed[a].append((b,(w>>i)&1))
            signed[b].append((a,(w>>i)&1))
    labels = {}
    for root in V:
        if root in labels:
            continue
        labels[root] = 0
        queue = [root]
        while queue:
            v = queue.pop()
            for u,bit in signed[v]:
                if u not in labels:
                    labels[u] = labels[v]^bit
                    queue.append(u)
                if labels[u] != labels[v]^bit:
                    return False
    return True
weights = []
for domain in (cycle, all_edges ^ cycle):
    singletons = [1 << i for i in range(len(E)) if domain & (1 << i)]
    weights.extend(x ^ singletons[0] for x in singletons[1:])
assert len(weights) == 68
for w in weights:
    assert admissible(w)
    x = solve(image,w)
    assert even(x) and balanced(w,x) and balanced(w,x ^ all_edges)
x = solve(image,all_edges)
assert even(x) and balanced(all_edges,x) and balanced(all_edges,x ^ all_edges)
bad = next(w for w in weights if not (balanced(w,x) and balanced(w,x ^ all_edges)))
print("All 68 admissible basis weights and all-ones checked individually.")
print("All-ones partition fails for admissible weight supported on",
      [e for i,e in enumerate(E) if (bad >> i)&1])
