"""Three-orientations, omitted triangle assignments and exact sign systems."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from orders import Disk, sides
from check_orders import CASES, mono, connected, red_sets


def matching(rows):
    """Match each row to a distinct slot, or return None."""
    taken = {}
    def augment(row, seen):
        for slot in rows[row]:
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in taken or augment(taken[slot], seen):
                taken[slot] = row
                return True
        return False

    if not all(augment(i, set()) for i in range(len(rows))):
        return None
    answer = [None]*len(rows)
    for slot, i in taken.items():
        answer[i] = slot
    return answer


def construct(d, R):
    """Use two matchings to realize a connected coloring."""
    interior = set(d.sites)-set(d.F)
    special = {v for v in interior if all((u in R) == (v in R) for u in d.N[v])}
    missed = [t for t in d.T if mono(t, R)]
    mixed = sorted(e for e in d.E-d.rim if not mono(e, R))
    rows = [[(v, k) for v in t if v in interior for k in range(1+(v in special))]
            for t in missed]
    rows += [[(v, k) for v in e if v in interior for k in (0, 1)] for e in mixed]
    assignment = matching(rows)
    assert assignment is not None and len(assignment) == 2*len(interior)
    owner = {t: v for t, (v, _) in zip(missed, assignment)}
    q = Counter(owner.values())
    out = [set() for _ in d.sites]
    for e, (v, _) in zip(mixed, assignment[len(missed):]):
        w, = set(e)-{v}
        out[v].add(w)
    same = sorted(e for e in d.E-d.rim if mono(e, R))
    rows = [[(v, k) for v in e if v in interior for k in range(q[v]+1)]
            for e in same]
    assignment = matching(rows)
    assert assignment is not None
    for e, (v, _) in zip(same, assignment):
        w, = set(e)-{v}
        out[v].add(w)
    assert all(len(out[v]) == 3 for v in interior)
    assert all((q[v] == 2) == (v in special) for v in interior)
    for v in interior:
        # Every site must reach its own color on the rim.
        reached = [v]
        for w in reached:
            for u in out[w]:
                if u not in reached and (u in R) == (v in R):
                    reached.append(u)
        assert set(d.F) & set(reached)
    return out, owner


def signs(d, out, owner):
    """Solve the linear equations over Q. Enumerate free signs only."""
    x, y, z = d.F
    q = Counter(owner.values())
    rows = []
    def put(coef, rhs=0):
        rows.append([Fraction(coef.get(v, 0)) for v in d.sites] + [Fraction(rhs)])
    for v in d.sites:
        if v in d.F:
            put({v: 1}, -1 if v == y else 1)
        else:
            coef = {u: 1 for u in out[v]}
            coef[v] = 1-2*q[v]
            put(coef)
    for a, b, c in owner:
        put({a: 1, b: -1})
        put({b: 1, c: -1})
    pivots = []
    for i in d.sites:
        k = len(pivots)
        j = next((j for j in range(k, len(rows)) if rows[j][i]), None)
        if j is None:
            continue
        pivots.append(i)
        rows[k], rows[j] = rows[j], rows[k]
        rows[k] = [v/rows[k][i] for v in rows[k]]
        for t, row in enumerate(rows):
            if t == k or not row[i]:
                continue
            rows[t] = [a-b*row[i] for a, b in zip(row, rows[k])]
    free = sorted(set(d.sites) - set(pivots))
    if any(row[-1] for row in rows[len(pivots):]):
        return len(free), []
    result = []
    for values in product((1, -1), repeat=len(free)):
        vector = dict(zip(free, values))
        for v, row in zip(pivots, rows):
            vector[v] = row[-1] - sum(row[j]*vector[j] for j in free)
        if all(abs(w) == 1 for w in vector.values()):
            result.append({v for v in d.sites if vector[v] == 1})
    return len(free), result


def all_three(d):
    """All three-orientations on the small disks."""
    out = [set() for _ in d.sites]
    edges = sorted(d.E - d.rim)
    def choose(i):
        if i == len(edges):
            assert all(len(out[v]) == 3 for v in d.sites if v not in d.F)
            yield out
            return
        for v, w in (edges[i], edges[i][::-1]):
            if v in d.F or len(out[v]) == 3:
                continue
            out[v].add(w)
            yield from choose(i+1)
            out[v].remove(w)
    yield from choose(0)


def test(name, d):
    good = [R for R in red_sets(d) if connected(d, R, d.E)]
    special = 0
    for R in good:
        out, owner = construct(d, R)
        nullity, answers = signs(d, out, owner)
        assert answers == [R]
        special += int(any(k == 2 for k in Counter(owner.values()).values()))
        for S in answers:
            assert connected(d, S, d.E)
            assert set(owner) == {t for t in d.T if mono(t, S)}
    hit = set()
    ham = set()
    nullities = Counter()
    paircount = 0
    multi = 0
    x, y, z = d.F
    alternatives = [Disk(d.P, (y, z, x), d.T), Disk(d.P, (z, x, y), d.T)]
    for out in all_three(d):
        nullity, solutions = signs(d, out, {})
        assert len(solutions) <= 1
        nullities[nullity] += 1
        for R in solutions:
            assert all(not mono(t, R) for t in d.T)
            assert connected(d, R, d.E)
            ham.add(frozenset(R))
        turns = list(solutions)
        for other in alternatives:
            _, more = signs(other, out, {})
            assert len(more) <= 1
            turns.extend(more)
        for R, S in combinations(turns, 2):
            diff = R ^ S
            crossed = [e for e in d.E if not mono(e, diff)]
            assert crossed and connected(d, diff, d.E)
            multi += 1
        certified = {}
        for R in red_sets(d):
            q = {v: sum((w in R) == (v in R) for w in out[v])-1
                 for v in d.sites if v not in d.F}
            if min(q.values()) < 0:
                continue
            misses = [t for t in d.T if mono(t, R)]
            assert sum(q.values()) == len(misses)
            # Even without the extra bound at sites touching a mixed
            # edge, the local conditions imply both classes connected.
            candidates = [[(v, k) for v in t for k in range(q.get(v, 0))]
                          for t in misses]
            if matching(candidates) is None:
                continue
            assert R in good
            key = tuple(misses), tuple(sorted(q.items()))
            assert key not in certified
            certified[key] = R
            hit.add(frozenset(R))
            paircount += 1
    assert hit == set(map(frozenset, good))
    assert ham == {frozenset(R) for R in good if all(not mono(t, R) for t in d.T)}
    print(name, 'connected', len(good), 'missed stars', special, 'orientations',
          sum(nullities.values()), 'nullity', dict(sorted(nullities.items())),
          'pairs', paircount, 'Hamiltonian', len(ham), 'turn pairs', multi, flush=True)


def large_nullity(m):
    """Subdivide m different faces by affinely transformed copies."""
    from geometry import supports
    P = [(0, 0), (12, 0), (0, 12), (6, 3), (6, 5), (3, 5),
         (4, 6), (8, 3), (5, 2), (6, 4)]
    T = [tuple(map(int, t)) for t in
         '012 025 124 356 246 256 137 147 018 138 058 358 369 379 469 479'.split()]
    patch = Disk(P, T[0], T)
    assert patch.four_connected()
    supports(P, [0, 0, 0, 12, 9, 10, 11, 8, 10, 11], T[1:])
    heads = [set(map(int, t)) for t in '156 127 028 245 139 013 346'.split()]
    assert {tuple(sorted((v, w))) for v, N in enumerate(heads, 3) for w in N} == patch.E-patch.rim
    null = [0, 0, 0, 1, 1, 1, -2, -1, -1, 0]
    assert all(null[v]+sum(null[w] for w in N) == 0
               for v, N in enumerate(heads, 3))
    colors = {0, 2, 3, 6, 7}
    assert signs(patch, [set(), set(), set()]+heads, {}) == (1, [colors])

    sites = [(0, 0), (1, 0), (0, 1)]
    faces = [(0, 1, 2)]
    out = [set(), set(), set()]
    red = {0, 2}
    for _ in range(m):
        t = faces.pop()
        v = len(sites)
        sites.append(tuple(Fraction(sum(sites[u][j] for u in t), 3) for j in (0, 1)))
        out.append(set(t))
        if sum(u in red for u in t) == 1:
            red.add(v)
        faces.extend((v, a, b) for a, b in sides(t))
    copies, faces = faces[:m], faces[m:]
    for t in copies:
        maj = sum(v in red for v in t) == 2
        a, c = [v for v in t if (v in red) == maj]
        b, = set(t)-{a, c}
        ids = [a, b, c] + list(range(len(sites), len(sites)+7))
        for i, (x, y) in enumerate(P[3:], 3):
            sites.append(tuple(Fraction((12-x-y)*sites[a][j]+x*sites[b][j]
                                        + y*sites[c][j], 12) for j in (0, 1)))
            out.append({ids[u] for u in heads[i-3]})
            if (i in colors) == maj:
                red.add(ids[i])
        faces.extend(tuple(ids[u] for u in tri) for tri in T[1:])
    d = Disk(sites, (0, 1, 2), [(0, 1, 2)]+faces)
    assert d.n == 8*m+3
    assert sum(len(W) for W in out) == 3*d.n-9
    assert {tuple(sorted((v, w))) for v, N in enumerate(out) for w in N} == d.E-d.rim
    assert all(not mono(t, red) for t in d.T) and connected(d, red, d.E)
    assert signs(d, out, {}) == (m, [red])
    print('sites', d.n, 'nullity', m, 'sign vectors', 1)


if __name__ == '__main__':
    for name, P, words in CASES:
        T = [(0, 1, 2)] + [tuple(map(int, w)) for w in words.split()]
        test(name, Disk(P, T[0], T))
    rows = [(0, 0, 1), (9472485, -7014336, 27237961),
            (1, 0, 1), (0, -1, 1), (15396050, -105945700, 217903688),
            (16940874, -39017244, 108951844), (50530358, -100267428, 217903688),
            (76583606, -102271524, 217903688), (4838013, -17133977, 27237961),
            (13851226, -63922312, 108951844)]
    from motion import BASE, RIM
    P = [(Fraction(a, c), Fraction(b, c)) for a, b, c in rows]
    test('ten sites', Disk(P, RIM, BASE))
    for k in (1, 2, 3, 5):
        large_nullity(k)
