"""Full cube tests of the conical-insertion theorem.

Both enumerations use the same input and orientation predicate. The direct
search does not compute visibility dependencies or use far-facet choices.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import cache


P = dict(zip("ABCDEFGH", [(0, 0, 0), (0, 6, 6), (6, 0, 6), (6, 6, 0),
                         (6, 0, 0), (0, 6, 0), (0, 0, 6), (6, 6, 6)]))



def key(t):
    return ''.join(sorted(t))


T0 = dict(O='ABCD', E='ACDE', F='ABDF', G='ABCG', H='BCDH')


@cache
def faces(s, k):
    return {key(row) for row in combinations(s, k)}


@cache
def volume(t):
    a, b, c, d = (P[v] for v in t)
    x, y, z = (v-u for u, v in zip(a, b))
    r, s, q = (v-u for u, v in zip(a, c))
    i, j, k = (v-u for u, v in zip(a, d))
    return x*(s*k-q*j) - y*(r*k-q*i) + z*(r*j-s*i)


def enumerate_hull(total):
    # Every set of three points is independent. In addition to five-site
    # circuits, enumerate flat four-site circuits in their own plane.
    circuits = []
    for n in [4, 5]:
        for word in sorted(faces(''.join(P), n)):
            if n == 4:
                if volume(word):
                    continue
                extra = next(x for x in P if volume(word[:3]+x))
            else:
                extra = ''
            co = [(-1)**i * volume(word[:i]+word[i+1:]+extra) for i in range(n)]
            if 0 in co:
                assert n == 5
                continue
            pos = frozenset(x for x, y in zip(word, co) if y > 0)
            neg = frozenset(word)-pos
            assert min(len(pos), len(neg)) >= 2
            circuits.append((pos, neg))

    def conflict(s, t):
        a, b = set(s), set(t)
        return any((u <= a and v <= b) or (v <= a and u <= b) for u, v in circuits)

    cells = sorted(t for t in faces(''.join(P), 4) if volume(t))
    allowed = []
    weights = [abs(volume(t)) for t in cells]
    for i, s in enumerate(cells):
        allowed.append(sum(1 << j for j, t in enumerate(cells) if i < j and not conflict(s, t)))

    # On the top square BGCH every mesh must have one cell on the
    # boundary triangle containing BG. No other cell owns that triangle.
    # An interior face on BG does not enter this condition.
    top = [i for i, t in enumerate(cells)
           if 'B' in t and 'G' in t and ('C' in t or 'H' in t)]
    seen = set()

    def visit(mesh, tail, need):
        if need == 0:
            assert mesh not in seen
            seen.add(mesh)
            return
        while tail:
            bit = tail & -tail
            tail ^= bit
            j = bit.bit_length()-1
            if weights[j] <= need:
                visit(mesh | {cells[j]}, tail & allowed[j], need-weights[j])

    for i in top:
        options = allowed[i] | sum(1 << j for j in range(i) if allowed[j] >> i & 1)
        visit(frozenset({cells[i]}), options, total-weights[i])
    return seen


def ideals(old):
    incidence = defaultdict(list)
    for t in old:
        for f in faces(t, 3):
            opposite, = set(t)-set(f)
            incidence[f].append((t, volume(f+opposite)))
    arrows, visible, flat, far = set(), set(), set(), set()
    tie = False
    for f, owners in incidence.items():
        z = volume(f+'p')
        if len(owners) == 2:
            (x, u), (y, v) = owners
            assert u*v < 0
            tie |= z == 0
            if u*z >= 0:
                arrows.add((x, y))
            if v*z >= 0:
                arrows.add((y, x))
        else:
            (x, u), = owners
            (far if u*z > 0 else visible if u*z < 0 else flat).add(f)
    panels = []
    for i, j in product(range(3), [0, 6]):
        sq = key(v for v in P if v != 'p' and P[v][i] == j)
        tris = faces(sq, 3)
        fixed = tris & far
        if not fixed:
            continue
        assert len(fixed) == 2
        panels.append((fixed, tris-fixed))
    meshes = set()
    for n in range(len(old)+1):
        for row in combinations(old, n):
            lost = set(row)
            if any(x not in lost and y in lost for x, y in arrows):
                continue
            front = visible.copy()
            for t in lost:
                front ^= faces(t, 3)
            front -= flat
            choices = [front]
            for fixed, other in panels:
                if fixed <= front:
                    choices += [(w-fixed) | other for w in choices]
            for w in choices:
                assert all(volume(f+'p') for f in w)
                cells = (old-lost) | {key(f+'p') for f in w}
                assert cells not in meshes
                meshes.add(cells)
    return meshes, bool(flat) and tie


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    base = 6 * 6**3
    cube = enumerate_hull(base)
    assert Counter(map(len, cube)) == {5: 2, 6: 72}
    total = mixed = 0
    for z, expected in [((0, 3, -3), 2202), ((3, 3, -3), 3126),
                        ((-3, 3, -3), 2188), ((1, 2, -5), 3946)]:
        P['p'] = z
        volume.cache_clear()
        # One additional pyramid of base area 36 per negative coordinate.
        pool = enumerate_hull(base + 72*sum(-x for x in z if x < 0))
        count = 0
        for old in cube:
            direct = {M for M in pool if all('p' in t or t in old for t in M)}
            inferred, both = ideals(old)
            assert inferred == direct
            mixed += both
            count += len(direct)
            if z == (0, 3, -3) and old == frozenset(T0.values()):
                hist = Counter(key(x for x, t in T0.items() if t not in M) for M in direct)
                assert hist == {'': 1, 'F': 1, 'EFO': 1, 'EFGO': 2, 'EFHO': 4, 'EFGHO': 16}
                print("Five-cell example", sorted(hist.items()))
        print(z, len(pool), "meshes of P,", count, "old mesh and conical insertion pairs")
        assert count == expected
        total += count
    print("All 296 inputs match.", total, "pairs,", mixed, "mixed coplanarity inputs")
    assert (total, mixed) == (11462, 32)
