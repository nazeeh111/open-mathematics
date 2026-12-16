"""Independent whole-hull enumeration using affine circuits and exact volumes.

No fan, clipping, one-cell, angular or forced-end lemma is used to prune
fillings. The builder is not imported. Run with Python 3.10+.
"""

import json
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
from pathlib import Path


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def sub(mask, size):
    return [sum(1 << i for i in J) for J in combinations(bits(mask), size)]


def components(vertices, adj):
    while vertices:
        fringe = vertices & -vertices
        part = 0
        while fringe:
            b = fringe & -fringe
            fringe ^= b
            part |= b
            vertices ^= b
            fringe |= adj[b.bit_length()-1] & vertices
        yield part


def hamiltonian(adj):
    """Independent endpoint search. Every articulation must separate the ends."""
    full = (1 << len(adj))-1
    assert list(components(full, adj)) == [full]
    ends = set(combinations(range(len(adj)), 2))
    for i in range(len(adj)):
        sides = list(components(full ^ (1 << i), adj))
        if len(sides) > 2:
            return False
        if len(sides) == 2:
            ends = {(s, t) for s, t in ends if i not in (s, t) and
                    bool((1 << s) & sides[0]) != bool((1 << t) & sides[0])}

    def extend(i, unseen, end):
        if unseen == end:
            return bool(adj[i] & end)
        choices = adj[i] & (unseen ^ end)
        for j in bits(unseen ^ end):
            # The final endpoint is exempt. Each other vertex needs
            # two path neighbors, with only i available outside unseen.
            if (adj[j] & unseen).bit_count() < 2:
                choices &= 1 << j
                if not choices:
                    return False
        return any(extend(k, unseen ^ (1 << k), end) for k in bits(choices))

    return any(extend(i, full ^ (1 << i), 1 << j) for i, j in ends)


class Hull:
    def __init__(self, points):
        self.labels = list(points)
        self.names = {s: 1 << i for i, s in enumerate(self.labels)}
        self.full = (1 << len(points))-1
        self.all = sub(self.full, 4)
        self.index = {tet: i for i, tet in enumerate(self.all)}
        self.faces = {t: sub(t, 3) for t in self.all}
        self.triples = sub(self.full, 3)
        self.owners = defaultdict(int)
        for i, tet in enumerate(self.all):
            for f in self.faces[tet] + sub(tet, 2):
                self.owners[f] |= 1 << i

        # Remove (positive) homogeneous scales exactly. Coordinates in
        # the common affine chart are (A,C,t)/(A+C+h-t).
        rows = list(points.values())
        scale = [a+c+h-t for a, c, h, t in rows]
        assert all(x > 0 for x in scale)
        self.sign, self.vol = {}, {}
        common = prod(scale)
        for tet in self.all:
            i, j, k, l = bits(tet)
            a, c, _, t = rows[i]
            steps = [(scale[i]*rows[q][0]-scale[q]*a, scale[i]*rows[q][1]-scale[q]*c,
                      scale[i]*rows[q][3]-scale[q]*t) for q in (j, k, l)]
            (x, y, z), (u, v, w), (r, s, b) = steps
            det = x*(v*b-w*s) + y*(w*r-u*b) + z*(u*s-v*r)
            assert det and det % (scale[i]**2) == 0
            self.sign[tet] = 1 if det > 0 else -1
            self.vol[tet] = abs(det) // (scale[i]**2) * (
                common // (scale[i]*scale[j]*scale[k]*scale[l]))

        # A signed five-set has complementary Radon faces of sizes 2,3.
        # Cells conflict if they contain opposite faces of any circuit.
        forbidden = defaultdict(int)
        for block in sub(self.full, 5):
            pos = sum(1 << v for i, v in enumerate(bits(block))
                      if self.sign[block ^ (1 << v)] == (-1)**i)
            neg = block ^ pos
            assert {pos.bit_count(), neg.bit_count()} == {2, 3}
            forbidden[pos] |= self.owners[neg]
            forbidden[neg] |= self.owners[pos]
        self.conflict = {}
        for tet in self.all:
            banned = 0
            for f in self.faces[tet] + sub(tet, 2):
                banned |= forbidden[f]
            self.conflict[tet] = banned

    def mask(self, labels):
        return sum(self.names[z] for z in set(labels))

    def side(self, f, i):
        return self.sign[f | (1 << i)] * (-1)**((f >> i).bit_count())

    def hull(self, vertices, connectivity=4):
        support, graph = {}, [0]*len(self.names)
        for f in self.triples:
            if f & ~vertices:
                continue
            signs = {self.side(f, i) for i in bits(vertices ^ f)}
            if len(signs) == 1:
                support[f] = signs.pop()
                for i in bits(f):
                    graph[i] |= f ^ (1 << i)
        assert len(support) == 2*vertices.bit_count()-4
        for size in range(connectivity):
            for cut in sub(vertices, size):
                assert list(components(vertices ^ cut, graph)) == [vertices ^ cut]
        base = vertices & -vertices
        volume = sum(self.vol[f | base] for f in support if not f & base)
        return set(support), volume, graph

    def certify(self, cells, vertices, shell, volume, order=None):
        taken = 0
        boundary = Counter()
        for t in cells:
            assert t in self.index and not t & ~vertices
            assert not taken & self.conflict[t]
            taken |= 1 << self.index[t]
            boundary.update(self.faces[t])
        assert taken.bit_count() == len(cells)
        assert max(boundary.values()) <= 2
        assert {f for f, n in boundary.items() if n == 1} == shell
        assert sum(self.vol[t] for t in cells) == volume
        if order is not None:
            assert len(order) == len(cells) and set(cells) == set(order)
            assert all((s & t).bit_count() == 3 for s, t in zip(order, order[1:]))

    def fillings(self, shell, fixed):
        """Every allowed tet on the original vertices, no region reduction."""
        choices = (1 << len(self.all))-1
        open_faces = shell.copy()
        for t in fixed:
            choices &= ~self.conflict[t] & ~(1 << self.index[t])
            open_faces.symmetric_difference_update(self.faces[t])

        def dfs(active, available, chosen):
            if not active:
                yield fixed | set(chosen)
                return
            options = min((available & self.owners[f] for f in active), key=int.bit_count)
            for j in bits(options):
                t = self.all[j]
                yield from dfs(active.symmetric_difference(self.faces[t]),
                               available & ~self.conflict[t] & ~(1 << j), chosen+(t,))

        yield from dfs(open_faces, choices, ())


def check(path):
    raw = json.loads(path.read_text())
    m = raw['m']
    assert m >= 6 and m % 2 == 0 and raw['chart'] == "A+C+h-t"
    H = Hull({k: [int(x, 16) if isinstance(x, str) else x for x in v]
              for k, v in raw['points'].items()})
    assert len(H.names) == 2*m+8
    p = H.names['p']
    q = H.full ^ p
    sh, vol, g = H.hull(H.full)
    qsh, qvol, _ = H.hull(q)
    assert g[p.bit_length()-1] == H.mask(['a', 'c', 'r0', f'r{m}'])
    assert qsh - sh == {H.mask(['a', 'c', k]) for k in ['r0', f'r{m}']}

    def load(key):
        return {k: H.mask(t) for k, t in raw[key].items()}

    old, repair, coned = map(load, ['old', 'repair', 'coned'])
    assert len(old) == 4*m+7
    H.certify(list(old.values()), q, qsh, qvol, [old[k] for k in raw['order']])
    for mesh, word in [(repair, 'path'), (coned, 'conepath')]:
        H.certify(list(mesh.values()), H.full, sh, vol, [mesh[k] for k in raw[word]])
    assert set(old.values()) - set(repair.values()) == {old['W0'], old['W1']}

    # Derive all true visibility dependencies and the cone union.
    parents = {k: set() for k in old}
    top = defaultdict(list)
    for k, t in old.items():
        for f in H.faces[t]:
            u = (t ^ f).bit_length()-1
            top[f].append((k, H.side(f, u) == H.side(f, p.bit_length()-1)))
    for f, owners in top.items():
        if len(owners) == 2:
            (far, b1), (near, b2) = sorted(owners, key=lambda e: e[1])
            assert not b1 and b2
            parents[far].add(near)
        else:
            assert owners[0][1] == (f in sh)
    axis = H.mask(['a', 'c'])
    fan = {k for k, t in old.items() if t & axis == axis}
    assert fan == {f'T{i}' for i in range(m)}
    assert all(parents[k] <= fan for k in fan)
    exterior = {k: old[k] for k in old.keys()-fan}

    def cones(removed):
        front = qsh-sh
        for k in removed:
            front.symmetric_difference_update(H.faces[old[k]])
        return {t for k, t in old.items() if k not in removed} | {p | f for f in front}

    ideal = set(raw['ideal'])
    assert len(ideal) == 5 and all(parents[k] <= ideal for k in ideal)
    assert set(coned.values()) == cones(ideal)
    for size in range(5):
        for U in combinations(old, size):
            if all(parents[k] <= set(U) for k in U):
                assert len(set(U) - fan) < 2

    # Check every old exterior choice separately and every dual from scratch.
    expected = {frozenset(cones({f'T{i}' for i in range(j)})) for j in range(m+1)}
    assert len(expected) == m+1
    ledger, tested = {}, set()
    for drop in [None] + sorted(exterior):
        fixed = {t for k, t in exterior.items() if k != drop}
        kept, changed = set(), set()
        for T in H.fillings(sh, fixed):
            row = frozenset(T)
            bag = changed if drop and exterior[drop] not in T else kept
            assert row not in bag
            bag.add(row)
            if row in tested:
                assert row in expected
                continue
            H.certify(T, H.full, sh, vol)
            cells = sorted(T)
            adj = [sum(1 << j for j, b in enumerate(cells) if (a & b).bit_count() == 3)
                   for a in cells]
            assert not hamiltonian(adj)
            tested.add(row)
        assert kept == expected
        if changed:
            ledger[drop] = len(changed)
    exact = {6: {'W4': 7, 'n2R': 39, 'n4R': 19},
             8: {'W6': 9, 'n2R': 71, 'n4R': 47, 'n6R': 23}}
    if m in exact:
        assert ledger == exact[m], ledger
    print(path.name, 'fixed', len(expected), 'one extra', ledger, 'distinct',
          len(tested), 'Hamiltonian 0', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    paths = [Path(s) for s in sys.argv[1:]] or [
        Path(__file__).with_name(f'fan{m}.json') for m in [6, 8]]
    for f in paths:
        check(f)
