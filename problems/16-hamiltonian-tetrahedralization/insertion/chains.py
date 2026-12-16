"""Sharp examples for a starting mesh whose entire dual is a path.

Use the all-four-subset checker of audit.py to search the whole hull.
The loss filter only counts old tetrahedra already in conflict.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json

from audit import Hull, bits, hamiltonian
from make import chart, determinant


def make(s):
    assert s >= 1
    k = (s+1)//3 if s > 2 else 0
    m = k+1 if k > 1 else 1
    left = k-1 if k > 1 else (s-1)//2
    right = s-m-left
    points = dict(a=[1, 0, 0, 0], c=[0, 1, 0, 0], p=[2, 2, -2, 1-2*m])
    r = [f'r{i}' for i in range(m+1)]
    points.update({v: [j**2, j**3, 1, j] for j, v in enumerate(r)})
    a, c, p = 'a', 'c', 'p'
    core = [[a, c, r[i], r[i+1]] for i in range(m)]
    caps = [[p, a, c, r[i]] for i in (0, m)]
    powers = []

    def stack(tag, k, x, u, w, prev):
        tail = []
        for j in range(k):
            name = tag+str(j)
            # Successive integers keep the rows small. Check general
            # position now and certify the entire resulting hull later.
            M = 1000*m + 10*j + (tag == 'R')*100
            while True:
                z = [M**3*i + M**2*l + M*h - b for i, l, h, b in
                     zip(points[x], points[u], points[w], points[prev])]
                if all(determinant((*row, z)) for row in combinations(points.values(), 3)):
                    break
                M += 1
            assert chart(z) > 0
            _, _, h, t = z
            if tag == 'L' or m == 1:
                assert 0 < t < h
            else:
                assert (m-1)*h < t and 2*t < (2*m-1)*h
            points[name] = z
            powers.append(M)
            tail.append([x, u, w, name])
            prev, w = w, name
        return tail

    L = stack('L', left, a, r[0], r[1], c)
    if m == 1:
        R = stack('R', right, c, r[0], r[1], a)
    else:
        R = stack('R', right, a, r[m-1], r[m], c)
    old = L[::-1]+core+R
    assert len(old) == s

    if s < 3:
        # Start at a cap, finish at the only possible tail.
        route = caps+core+R
    elif m == 1:
        route = L[::-1] + [[a, p, r[0], r[1]], [c, p, r[0], r[1]]] + R
    else:
        # Absorb the middle from the right by clique expansions.
        block = [core[-1]]
        for j in range(m-2, 0, -1):
            host = block[0]
            assert set(host) == {a, c, r[j+1], r[m]}
            new = [[a, c, r[j], r[m]], [a, r[j], r[j+1], r[m]],
                   [c, r[j], r[j+1], r[m]]]
            next_cell = block[1] if len(block) > 1 else R[0]
            if len(set(next_cell) & set(new[1])) == 3:
                new[1], new[2] = new[2], new[1]
            block[:1] = new
        route = L[::-1]+[core[0]]+caps+block+R
    return dict(s=s, m=m, loss=k, left=left, right=right, chart='A+C+h-t',
                parameters=powers, points=points, old=old, path=route)


def direct(H, faces, size, old, k):
    """No predetermined seam. Search all completions losing fewer than k."""
    banned = [sum(1 << i for i, t in enumerate(old) if H.conflict[u] & (1 << H.index[t]))
              for u in H.all]
    seen = set()
    tally = Counter()

    def complete(need, live, lost, cells):
        if not need:
            T = frozenset(cells)
            assert T not in seen
            seen.add(T)
            H.certify(cells, H.full, faces, size)
            cost = len(set(old)-T)
            assert cost == lost.bit_count() < k
            adj = [sum(1 << j for j, t in enumerate(cells) if (t & u).bit_count() == 3)
                   for u in cells]
            assert not hamiltonian(adj)
            tally[cost] += 1
            return
        available = min((live & H.owners[f] for f in need), key=int.bit_count)
        for i in bits(available):
            more = lost | banned[i]
            if more.bit_count() < k:
                t = H.all[i]
                complete(need.symmetric_difference(H.faces[t]),
                         live & ~H.conflict[t] & ~(1 << i), more, cells+[t])

    pool = sum(1 << i for i, b in enumerate(banned) if b.bit_count() < k)
    complete(faces, pool, 0, [])
    return [tally[i] for i in range(k)]


def run(data, exhaustive=True):
    s, m, k = (data[z] for z in ('s', 'm', 'loss'))
    H = Hull(data['points'])
    p = H.names['p']
    assert H.full.bit_count() == s+4
    sh, vol, g = H.hull(H.full, connectivity=3)
    qsh, qvol, _ = H.hull(H.full ^ p, connectivity=3)
    assert g[p.bit_length()-1] == H.mask(['a', 'c', 'r0', f'r{m}'])
    assert qsh - sh == {H.mask(['a', 'c', z]) for z in ['r0', f'r{m}']}
    old = [H.mask(t) for t in data['old']]
    path = [H.mask(t) for t in data['path']]
    H.certify(old, H.full ^ p, qsh, qvol, old)
    H.certify(path, H.full, sh, vol, path)
    assert len(old) == s
    assert all(((u & t).bit_count() == 3) == (j == i+1)
               for (i, u), (j, t) in combinations(enumerate(old), 2))
    assert len(set(old)-set(path)) == k == ((s+1)//3 if s >= 3 else 0)
    # Each transition used by the construction really is a circuit flip.
    caps = [p | t for t in qsh - sh]
    current = set(old + caps)
    moves = 0
    if m == 1 and s >= 3:
        current = set(path)
        assert len(set(old+caps) ^ current) == 5
        moves += 1
    for j in range(m-2, 0, -1):
        face = H.mask(['a', 'c', f'r{j+1}'])
        pair = {t for t in current if (face & t) == face}
        assert len(pair) == 2
        t, u = pair
        tips = t ^ u
        three = {(face ^ (1 << v)) | tips for v in bits(face)}
        current = (current - pair) | three
        H.certify(current, H.full, sh, vol)
        moves += 1
    assert current == set(path)
    assert moves == (max(1, (s-2)//3) if s >= 3 else 0)
    counts = direct(H, sh, vol, old, k) if exhaustive else None
    print(f"s={s} m={m} minimum lost={k} flips={moves} below threshold={counts}", flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs='*', default=list(range(1, 15)))
    parser.add_argument("--write", type=Path)
    parser.add_argument("--witness-only", action='store_true')
    args = parser.parse_args()
    for s in args.sizes:
        obj = make(s)
        if args.write:
            (args.write / f'chain{s}.json').write_text(json.dumps(obj, indent=2)+'\n')
        elif s in [5, 14]:
            assert json.loads(Path(__file__).with_name(f'chain{s}.json').read_text()) == obj
        run(obj, not args.witness_only)
