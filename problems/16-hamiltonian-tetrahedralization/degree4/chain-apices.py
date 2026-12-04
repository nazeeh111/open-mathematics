"""Check high-degree pulling apices on four-connected non-Hamiltonian cores."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

catalogue = Path(__file__).resolve().parents[1] / 'catalogue'
sys.path.insert(0, str(catalogue))
from edge_budget import primal_facets
from verify import COUNTS


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def witness(rows, faces, n):
    neighbors = [0]*n
    for a,b,c in faces:
        neighbors[a] |= 1<<b | 1<<c
        neighbors[b] |= 1<<a | 1<<c
        neighbors[c] |= 1<<a | 1<<b
    # Every triangular face counts six times in the directed edge sum.
    triangles6 = sum((neighbors[a]&neighbors[b]).bit_count()
                     for a in range(n) for b in bits(neighbors[a]))
    if triangles6 != 6*len(faces):
        return None
    adj = [sum(1<<w for w in row) for row in rows]
    budget = 0
    def path(v, left):
        nonlocal budget
        budget -= 1
        if budget < 0:
            return None
        if not left:
            return (v,)
        remaining = left | 1<<v
        leaves = 0
        for w in bits(left):
            degree = (adj[w] & remaining).bit_count()
            if not degree:
                return None
            leaves += degree == 1
            if leaves > 1:
                return None
        for w in sorted(bits(adj[v]&left), key=lambda i:(adj[i]&left).bit_count()):
            tail = path(w,left ^ (1<<w))
            if tail is not None:
                return (v,)+tail
        return None
    for limit in (250, 10000, sys.maxsize):
        for apex in sorted(range(n),key=lambda i:-neighbors[i].bit_count()):
            degree = neighbors[apex].bit_count()
            if degree < 5:
                continue
            left = sum(1<<i for i,f in enumerate(faces) if apex not in f)
            for v in bits(left):
                budget = limit
                p = path(v,left^(1<<v))
                if p is not None:
                    assert len(set(p)) == len(p) == left.bit_count()
                    assert set(p) == set(bits(left))
                    assert all(w in rows[v] for v,w in zip(p,p[1:]))
                    return degree
    raise ValueError('no high-degree witness')


def audit(directory, order50):
    hashes = {name:d for d,name in map(str.split,(catalogue/'inputs.sha256').read_text().splitlines())}
    hashes['nonham50c4.pc']='5c97291dc37ca3e8241ca10842491d75b409f3141a04de223795714530c471b1'
    for n, expected in [(42,3),(44,3),(46,19),(48,30),(50,126)]:
        p = order50 if n==50 else directory/f'nonham{n}m4.pc'
        data = p.read_bytes()
        assert sha256(data).hexdigest()==hashes[p.name]
        stride = 4*n+1
        assert data.startswith(b'>>planar_code<<')
        assert len(data)==15+stride*COUNTS.get(n,126)
        counts = Counter()
        for i in range(15,len(data),stride):
            assert data[i]==n
            rows=[tuple(x-1 for x in data[k:k+3]) for k in range(i+1,i+stride,4)]
            faces, nv = primal_facets(rows)
            degree = witness(rows, faces, nv)
            if degree is not None:
                counts[degree] += 1
        assert sum(counts.values())==expected
        print(n,expected,dict(sorted(counts.items())),flush=True)

if __name__=='__main__':
    audit(Path(sys.argv[1]),Path(sys.argv[2]))
