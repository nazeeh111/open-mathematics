"""Check the sharp 12-point example independently of the local routing rules."""

from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations
from cases import determinant, axial, moves, side

CHAIN, RIM = 'bayzw', '0123456'
FAN = 'ab' + RIM
VERTICES = {'a': (0,0,1,0), 'b': (0,0,0,1)}
for j, letter in enumerate('yzw', 1):
    VERTICES[letter] = (20*j*j, 60*j*j + j**3, 2000, -2000*j)
for i, label in enumerate(RIM):
    VERTICES[label] = (10000, 10000*i, 10000*i*i, 10000*i*i + 1024*(i%2) + i**3)

def normalize(v):
    x, y, z, w = VERTICES[v]
    return x + 4*z + w


@cache
def det4(seq):
    return determinant([VERTICES[v] for v in seq])


def sign(seq):
    x = det4(tuple(seq))
    assert x
    return 1 if x > 0 else -1


def sixvolume(seq):
    q = abs(det4(tuple(seq)))
    vol = Fraction(q)
    for v in seq:
        vol /= normalize(v)
    return vol


@cache
def oriented(triangle, apex):
    return sign(tuple(sorted(triangle))+(apex,))


def supports(vertices):
    return {frozenset(f) for f in combinations(vertices, 3)
            if len({sign(f+(v,)) for v in vertices if v not in f}) == 1}


def expected(chain):
    end = {frozenset(chain[i:i+2]+v)
           for i in range(len(chain)-1) for v in '06'}
    outer = {side(v,i) for v in (chain[0],chain[-1]) for i in range(6)}
    return end | outer


def geometry():
    assert all(normalize(v)>0 for v in VERTICES)
    assert all(det4(k) for k in combinations(VERTICES,4))
    for j in range(2, len(CHAIN)+1):
        chain = CHAIN[:j]
        assert supports(chain+RIM) == expected(chain)
        if j > 2:
            old = chain[:-1]
            v = chain[-1]
            visible = {f for f in expected(old)
                       if oriented(f,v) != oriented(f,next(w for w in old+RIM if w not in f))}
            assert visible == {side(chain[-2],i) for i in range(6)}
    assert all(sign('ab'+i+j) == 1 for i,j in combinations(RIM,2))
    for f in combinations(RIM,3):
        assert sign(('a',)+f) == 1 and sign(('b',)+f) == -1
    for i in (2,4):
        ear = RIM[i-1:i+2]
        assert all(sign(ear+v) == -1 for v in 'a'+RIM if v not in ear)
    assert [sign(RIM[i:i+4]) for i in range(4)] == [1,-1,1,-1]
    cells = [frozenset(CHAIN[j:j+2]+RIM[i:i+2]) for i in range(6) for j in range(4)]
    for i in range(6):
        assert sum(len(c & axial(i)) == 3 for c in cells) == 1+(i>0)+(i<5)
    # Follow the three actual exterior paths. Their endpoints are the A ports.
    visited = set()
    for i in range(3):
        top = 3-i
        path = ([(i,j) for j in range(1,top+1)] +
                [(h,top) for h in range(i+1,6-i)] +
                [(5-i,j) for j in range(top-1,0,-1)])
        order = [4*i] + [4*h+j for h,j in path] + [4*(5-i)]
        assert not set(order) & visited and len(set(order)) == len(order)
        assert all(len(cells[u] & cells[v]) == 3 for u,v in zip(order,order[1:]))
        visited.update(order)
    assert visited == set(range(24))
    volume = sum(sixvolume(c) for c in cells)
    assert volume == sum(sixvolume(tuple(f)+('a',)) for f in expected(CHAIN) if 'a' not in f)
    print('495 determinants, 20 exterior facets, 24 cells, six times volume', volume,
          flush=True)


def completions():
    """Enumerate fillings directly by joining oppositely oriented faces."""
    @cache
    def candidates(f, s):
        return [f|{v} for v in FAN if v not in f and oriented(f,v) == s]

    @cache
    def faces(c):
        return [(c-{v}, oriented(c-{v},v)) for v in c]

    def expand(state, open_faces, used):
        if not open_faces:
            yield state
            return
        best = None
        for f,s in open_faces.items():
            options = [c for c in candidates(f,s) if c not in state and
                       all(g not in used and open_faces.get(g,t) == t for g,t in faces(c))]
            if not options:
                return
            if best is None or len(options) < len(best):
                best = options
                if len(best) == 1:
                    break
        for c in best:
            new, done = open_faces.copy(), used.copy()
            for g,t in faces(c):
                if g in new:
                    del new[g]
                    done.add(g)
                else:
                    new[g] = -t
            yield from expand(state|{c}, new, done)

    bd = {f: oriented(f,next(v for v in FAN if v not in f)) for f in expected('ab')}
    yield from expand(frozenset(), bd, set())


def distances(old):
    """Separate search through both directions of the flip graph."""
    flips = list(moves({v:VERTICES[v] for v in FAN}, consecutive=False))
    steps = flips + [(reverse,forward) for forward,reverse in flips]
    result = {old:0}
    todo = deque([old])
    while todo:
        mesh = todo.popleft()
        for before, after in steps:
            if before <= mesh:
                assert not after & mesh
                nxt = mesh - before | after
                if nxt not in result:
                    result[nxt] = result[mesh]+1
                    todo.append(nxt)
    return result


def hamiltonian(mesh):
    """Direct Hamiltonian cycle search with one dummy per exterior interval."""
    cells = list(mesh)
    n = len(cells)
    adj = [{j for j,c in enumerate(cells) if len(c & t)==3} for t in cells]
    for i in range(3):
        adj.append(set())
        for k in (i,5-i):
            u, = [j for j,t in enumerate(cells) if side('a',k) <= t]
            adj[u].add(n+i)
            adj[n+i].add(u)
    if min(map(len,adj)) < 2:
        return False
    def step(prev, free):
        if not free:
            return n in adj[prev]
        boundary = free | {prev,n}
        if any(len(adj[j] & boundary) < 2 for j in free):
            return False
        return any(step(j, free-{j}) for j in adj[prev] & free)
    return step(n,set(range(n+3))-{n})


def main():
    geometry()
    old = frozenset(map(axial, range(6)))
    assert not hamiltonian(old)
    dist = distances(old)
    assert len(dist) == 914
    print('Flip component',len(dist),flush=True)
    enumeration = list(completions())
    assert len(enumeration) == len(dist) and set(enumeration) == set(dist)
    original = sum(sixvolume(c) for c in old)
    assert all(sum(sixvolume(c) for c in m) == original for m in enumeration)
    wins = Counter((len(old-m), dist[m]) for m in enumeration if hamiltonian(m))
    assert min(w for w,d in wins) == min(d for w,d in wins) == 5
    assert wins[5,5]
    print('Oriented completions', len(enumeration), 'successful', sum(wins.values()))
    print('Loss, flip distance and counts',sorted(wins.items()))


if __name__ == '__main__':
    main()
