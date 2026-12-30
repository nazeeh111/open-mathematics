"""Universal fillings of small boundary spheres, using only oriented faces."""
from collections import defaultdict, Counter
from itertools import combinations, permutations, product
from functools import lru_cache
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions are required.")


def cycle(s):
    i = s.index(min(s))
    return s[i:] + s[:i]


def sides(s):
    return zip(s, s[1:]+s[:1])


def rotate(face, edge):
    a, b = edge
    j = face.index(a)
    p = face[j:] + face[:j]
    assert p[1] == b
    return p


def links(faces):
    nxt = defaultdict(dict)
    for f in faces:
        for i, v in enumerate(f):
            a, b = f[i-1], f[(i+1) % len(f)]
            assert a not in nxt[v]
            nxt[v][a] = b
    ans = {}
    for v, d in nxt.items():
        u = min(d)
        seq = [u]
        while len(seq) < len(d):
            seq.append(d[seq[-1]])
        assert d[seq[-1]] == u and len(set(seq)) == len(seq) >= 3
        ans[v] = tuple(seq)
    assert all(u in ans[v] for u in ans for v in ans[u])
    return ans


def standard(faces):
    """Choose a canonical word by trying both orientations and all directed edges."""
    nxt = links(faces)
    best = None
    for rev in (False, True):
        fs = [f[::-1] for f in faces] if rev else faces
        order = {v: q[::-1] if rev else q for v, q in nxt.items()}
        for a in order:
            for b in order[a]:
                v = [a, b]
                number = {a: 0, b: 1}
                while len(v) < len(order):
                    for x in v:
                        seq = order[x]
                        t = [k for k, y in enumerate(seq) if y in number]
                        if not t:
                            continue
                        k = min(t, key=lambda i: number[seq[i]])
                        for j in seq[k:] + seq[:k]:
                            if j not in number:
                                number[j] = len(v)
                                v.append(j)
                    assert len(v) == len(order)
                q = tuple(sorted(cycle(tuple(number[x] for x in f)) for f in fs))
                if best is None or q < best:
                    best = q
    return best


def split(faces, n):
    # Split the cyclic link along each pair of distinct neighbors.
    for x, ring in links(faces).items():
        for i, j in combinations(range(len(ring)), 2):
            a, b = ring[i], ring[j]
            cut = [ring[h] for h in range(i, j)]
            new = []
            for f in faces:
                if x in f and f[f.index(x)-1] in cut:
                    new.append(tuple(n if y == x else y for y in f))
                else:
                    new.append(f)
            new += [(x, n, a), (n, x, b)]
            yield standard(new)


def merge(faces):
    # Undo one diagonal while keeping a proper cellulation of the sphere.
    edge = {e: i for i, f in enumerate(faces) for e in sides(f)}
    degree = Counter(a for a, b in edge)
    mask = [sum(1 << v for v in f) for f in faces]
    for (a, b), i in edge.items():
        if a >= b or min(degree[a], degree[b]) <= 3:
            continue
        j = edge[b, a]
        if (mask[i] & mask[j]).bit_count() != 2:
            continue
        u = rotate(faces[i], (a, b))
        v = rotate(faces[j], (b, a))
        combined = u[1:]+v[1:]
        border = mask[i] | mask[j]
        nearby = {tuple(sorted(e)) for e in sides(combined)}
        other = []
        for k, h in enumerate(faces):
            if k in (i, j):
                continue
            meet = (border & mask[k]).bit_count()
            if meet > 1:
                if meet > 2 or not any(tuple(sorted(e)) in nearby for e in sides(h)):
                    break
            other.append(h)
        else:
            yield standard([combined] + other)


def boundaries(nmax):
    spheres = {standard([(0, 1, 2), (1, 0, 3), (0, 2, 3), (2, 1, 3)])}
    for n in range(4, nmax+1):
        all_types = set(spheres)
        todo = list(spheres)
        while todo:
            for p in merge(todo.pop()):
                if p not in all_types:
                    all_types.add(p)
                    todo.append(p)
        yield n, sorted(all_types)
        if n < nmax:
            spheres = {q for p in spheres for q in split(p, n)}


@lru_cache(None)
def triangulations(f):
    if len(f) <= 2:
        return ((),)
    ans = []
    for i in range(1, len(f)-1):
        ear = (f[0], f[i], f[-1])
        for left, right in product(triangulations(f[:i+1]), triangulations(f[i:])):
            ans.append((ear,)+left+right)
    return tuple(ans)


def sgn(t):
    return (-1)**sum(i > j for i, j in combinations(t, 2))


def bits(t):
    return sum(1 << i for i in t)


def oriented(t, sign):
    return tuple((t ^ (1 << v), (-1)**j * sign)
                 for j, v in enumerate(i for i in range(t.bit_length()) if (t >> i) & 1))


@lru_cache(None)
def elementary(surface):
    """Positive chains, each cell using some face of the boundary."""
    initial = dict(surface)
    assert len(initial) == len(surface)
    valid = {}
    n = max(initial).bit_length()
    for t in combinations(range(n), 4):
        q = bits(t)
        signs = {sign * initial[u] for u, sign in oriented(q, 1) if u in initial}
        if len(signs) != 1:
            continue
        valid[q] = oriented(q, signs.pop())
    owners = defaultdict(set)
    for q, faces in valid.items():
        for entry in faces:
            owners[entry].add(q)
    results = []

    def go(active, seen, cells):
        if not active:
            results.append(tuple(sorted(cells)))
            return
        choice = min((owners[entry] for entry in active.items()), key=len)
        for q in choice:
            if q in cells:
                continue
            more = dict(active)
            touched = set()
            for f, sign in valid[q]:
                if f in more:
                    if more.pop(f) != sign:
                        break
                elif f in seen:
                    break
                else:
                    more[f] = -sign
                touched.add(f)
            else:
                go(more, seen | touched, cells+(q,))
    go(initial, set(initial), ())
    return tuple(results)


def generate(n, p):
    cells = set()
    flat = set()
    for f in p:
        flat |= {bits(t) for t in combinations(f, 4)}
    for parts in product(*(triangulations(f) for f in p)):
        s = tuple(sorted((bits(t), sgn(t)) for poly in parts for t in poly))
        for t in elementary(s):
            if flat.isdisjoint(t):
                cells.add(t)
    return sorted(cells, key=lambda t: (len(t), t))


def validate(p, cells, n):
    """Reconstruct every boundary triangulation from its proposed positive cells."""
    assert len(set(cells)) == len(cells) and cells
    row = {v: i for i, f in enumerate(p) for v in [bits(f)]}
    used = [Counter() for f in p]
    record = defaultdict(list)
    for t in cells:
        assert t.bit_count() == 4 and 0 < t < 1 << n
        assert not any(t & r == t for r in row)
        tests = []
        for f, s in oriented(t, 1):
            for r, idx in row.items():
                if f & r != f:
                    continue
                a = tuple(i for i in p[idx] if (1 << i) & f)
                assert len(a) == 3
                tests.append(s * sgn(a))
                used[idx][f] += 1
        assert tests and len(set(tests)) == 1
        for f, s in oriented(t, tests[0]):
            record[f].append(s)
    boundary = set()
    for f, poly in enumerate(p):
        assert any(used[f] == Counter(bits(a) for a in tri) for tri in triangulations(poly))
        boundary.update(used[f])
    assert {f for f, sides in record.items() if len(sides) == 1} == boundary
    assert all(len(a) == 1 or sorted(a) == [-1, 1] for a in record.values())


def residual(p):
    """Recognize the two marked boundaries by degree, edge and facet incidences."""
    v = links(p)
    if len(v) != 8 or any(len(q) != 3 for q in p):
        return "-", []
    small = sorted(x for x, h in v.items() if len(h) == 3)
    shape = sorted(map(len, v.values()))
    if shape == [3]*4+[6]*4:
        name = "T"
        big = sorted(set(v)-set(small))
        assert all(len(set(v[x]) & set(big)) == 3 for x in small)
        assert all(b in v[a] for a, b in combinations(big, 2))
        edges = list(combinations(big, 2))
    elif shape == [3]*2+[5]*6 and set(v[small[0]]).isdisjoint(v[small[1]]):
        name = "O"
        edges = [edge for x in small for edge in combinations(v[x], 2)]
    else:
        return "-", []
    marks = sorted(bits(f) for f in p)
    pairs = [tuple(j for j, f in enumerate(marks) if f & bits(e) == bits(e)) for e in edges]
    assert all(len(q) == 2 for q in pairs)
    assert sorted(i for q in pairs for i in q) == list(range(12))
    return name, sorted(pairs)


def write():
    levels = [1, 2, 7, 34, 257]
    triangles = [1, 1, 2, 5, 14]
    totals = [1, 4, 36, 532, 11224]
    exceptions = []
    for n, all_types in boundaries(8):
        assert len(all_types) == levels[n-4]
        assert sum(all(len(f) == 3 for f in p) for p in all_types) == triangles[n-4]
        count = 0
        for i, p in enumerate(all_types):
            pool = generate(n, p)
            assert pool
            marked = sorted(bits(t) for t in p if len(t) == 3)
            name, exceptional = residual(p)
            if exceptional:
                exceptions.append(name)
            print(n, i, len(marked), len(pool), name, *marked)
            if exceptional:
                print(*(v for q in exceptional for v in q))
            for m in pool:
                validate(p, m, n)
                print(len(m), *m)
            count += len(pool)
        print(f"{n} vertices, {len(all_types)} boundaries, {count} lists.", file=sys.stderr)
        assert count == totals[n-4]
    assert sorted(exceptions) == ["O", "T"]


if __name__ == "__main__":
    write()
