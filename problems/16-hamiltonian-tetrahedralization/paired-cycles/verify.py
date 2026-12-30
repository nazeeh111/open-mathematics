"""Exact vertical contacts on a bipyramid. Python 3.10+, standard library."""
from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run this check without -O.")

A, B = -2, -1

def words(m):
    """Lexicographic order on quadruples. Identify opposite global signs."""
    Q = list(combinations(range(m), 4))
    packets = [[Q.index(t) for t in combinations(p, 4)]
               for p in combinations(range(m), 5)]
    assert 3 <= m <= 6
    if not Q:
        yield {}
        return
    for rest in product((1, -1), repeat=len(Q)-1):
        signs = (1,)+rest
        if all(sum(signs[a]!=signs[b] for a,b in zip(row,row[1:])) <= 1
               for row in packets):
            yield dict(zip(Q, signs))

def shell(m):
    sides = [(i,i+1) for i in range(m-1)]+[(0,m-1)]
    return {(p,i,j): (-1 if j==i+1 else 1)*(1 if p==A else -1)
            for p in (A,B) for i,j in sides}

def fillings(m, w):
    """Each candidate is a sorted tuple. Signed triangular faces use boundary signs."""
    outside = shell(m)
    cells = {}
    owners = defaultdict(set)
    for t in combinations(range(A,m),4):
        if t[:2] == (A,B):
            continue
        s = 1 if t[0]==A else -1 if t[0]==B else w[t]
        if not s:
            continue
        sides = {(t[:i]+t[i+1:], (-1)**i*s) for i in range(4)}
        if any(outside.get(f,b)!=b for f,b in sides):
            continue
        cells[t] = sides
        for z in sides:
            owners[z].add(t)
    avoid = {t:set().union(*(owners[z] for z in sides))
             for t,sides in cells.items()}

    def extend(mesh, need, valid):
        if not need:
            yield mesh
            return
        options = min((owners[z] & valid for z in need), key=len)
        for t in sorted(options):
            new = (need-cells[t]) | {(f,-b) for f,b in cells[t]-need}
            yield from extend(mesh+(t,), new, valid-avoid[t])
    yield from extend((), set(outside.items()), set(cells))

def cycle(mesh, m, marked):
    """Keep one degree-two external vertex per mark, even for equal owner pairs."""
    n = len(mesh)
    adj = [set() for _ in mesh]
    for i,j in combinations(range(n),2):
        if len(set(mesh[i]) & set(mesh[j])) == 3:
            adj[i].add(j)
            adj[j].add(i)
    for e in marked:
        side = {e,(e+1)%m}
        adj.append(set())
        for p in (A,B):
            u, = [i for i,t in enumerate(mesh) if side | {p} <= set(t)]
            adj[u].add(len(adj)-1)
            adj[-1].add(u)
    # Each degree-two vertex forces both incident edges.
    fixed = [set() for _ in adj]
    for i,v in enumerate(adj):
        if len(v)<2:
            return False
        if len(v)==2:
            for u in v:
                fixed[u].add(i)
    for u,v in enumerate(fixed):
        if len(v)>2:
            return False
        if len(v)==2:
            for j in adj[u]-v:
                adj[j].remove(u)
            adj[u] = v
    root = min(range(len(adj)),key=lambda i:len(adj[i]))

    def visit(u,left):
        if not left:
            return root in adj[u]
        return any(visit(v,left-{v}) for v in adj[u] & left)
    return visit(root,set(range(len(adj)))-{root})

def best(meshes,m,marks):
    # Pole links always contribute m-2 cells each.
    return next((len(s)-2*(m-2) for s in meshes if cycle(s,m,marks)), None)

def alternating(w,last):
    """Read [i, i+1, i+2, i+last] with cyclic subscripts."""
    def sign(i):
        q = [(i+d)%6 for d in (0,1,2,last)]
        inv = sum(a>b for a,b in combinations(q,2))
        return (-1)**inv * w[tuple(sorted(q))]
    return all(sign(i)==(-1)**i*sign(0) for i in range(6))

def examine(m):
    full = Counter()
    total = 0
    for w in words(m):
        meshes = sorted(fillings(m,w), key=len)
        total += len(meshes)
        assert len({frozenset(x) for x in meshes}) == len(meshes)
        marks = set(range(m))
        cost = best(meshes,m,marks)
        full[cost] += 1
        if m==6:
            a,b = alternating(w,3), alternating(w,4)
            assert not b or a
            assert cost == (None if b else 4 if a else 3)
        for e in marks:
            assert best(meshes,m,marks-{e}) == min(2,m-3)
    print("Strict rim signs", m, "fillings", total, "all marked", dict(full))
    assert (total,full) == {
        3:(1,{None:1}), 4:(3,{None:1}), 5:(70,{2:5}), 6:(6490,{3:48,4:18,None:8})
    }[m]


def weak_cases():
    from nonagon import packet_words, works, H, J
    for m in (5,6):
        total = 0
        counts = Counter()
        for w in packet_words(m):
            meshes = sorted(fillings(m,w), key=len)
            total += len(meshes)
            assert len({frozenset(x) for x in meshes}) == len(meshes)
            marks = set(range(m))
            cost = best(meshes,m,marks)
            counts[cost] += 1
            if m == 6:
                assert cost == (3 if works(w,6,[H]) else 4 if works(w,6,[J]) else None)
                if cost == 3:
                    # Necessary pair of agreeing nonzero opposite signs.
                    from nonagon import sign
                    p = [sign(w,[(i+j)%6 for j in range(4)]) for i in range(6)]
                    assert any(p[i] and p[i]==p[i+3] for i in range(3))
                if any(w.values()):
                    for four in combinations(range(m),4):
                        assert best(meshes,m,four)==2
            else:
                assert cost == (2 if any(w.values()) else None)
                for e in marks:
                    outside = tuple(i for i in sorted(marks) if i!=(e+3)%5)
                    assert best(meshes,m,marks-{e}) == (2 if w[outside] else None)
        print("All packet words", m, "lists", total, "all marked", dict(counts))
        assert counts==({None:1,2:20} if m==5 else {None:115,3:348,4:84})


if __name__ == "__main__":
    for size in range(3,7):
        examine(size)
    weak_cases()
