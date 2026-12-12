"""The four-contact test on a stacked simplicial hull in general position.

Python 3.10+. Inputs to rigid_pair are a point list, its tree mesh and four
marked facets (all simplices stored as increasing tuples), on the hypotheses
of the theorem. Returns a unique pairing, or None if at least two are possible.
The test function independently calculates exact attainable pairings.
"""

from collections import Counter, defaultdict
from itertools import combinations
import random

from geometry import det, facets, outer, sign
from obstruction import fillings


def crosses(P, edge, triangle):
    a, b = edge
    i, j, k = triangle
    if det(P, *triangle, a)*det(P, *triangle, b) >= 0:
        return False
    return len({sign(det(P, a, b, r, s)) for r,s in [(i,j),(j,k),(k,i)]}) == 1


def order(unordered):
    return tuple(sorted(tuple(sorted(pair)) for pair in unordered))


def rigid_pair(P, T, marks):
    A, B, C, D = marks
    V = set(range(len(P)))
    for u, v in [((A,B), (C,D)), ((A,C), (B,D)), ((A,D), (B,C))]:
        e, f = (set(h) & set(k) for h, k in (u, v))
        if len(e) != 2 or len(f) != 2:
            continue
        if not all(e.issubset(t) or f.issubset(t) for t in T):
            continue
        if e.isdisjoint(f):
            J = e | f
            if tuple(sorted(J)) not in T:
                continue
            U = set().union(*(set(t) for t in T if e.issubset(t))) - J
            W = set().union(*(set(t) for t in T if f.issubset(t))) - J

            def blocked(i, j):
                left, right = tuple(e)+(j,), tuple(f)+(i,)
                return (any(crosses(P, h, right) for h in combinations(left, 2)) or
                        any(crosses(P, h, left) for h in combinations(right, 2)))

            if all(blocked(i,j) for i in U for j in W):
                return order((u,v))
        else:
            (p,), (x,), (y,) = e & f, e - f, f - e
            if any(x in t and y in t for t in T):
                continue
            cuts = [(set(t) & set(s)) - {p}
                    for t in T if x in t for s in T if y in s and len(set(t) & set(s)) == 3]
            (ab,) = cuts
            a, b = ab
            def arm(x0, a0, b0):
                return any(x0 in t and a0 in t and b0 not in t for t in T)
            if any(arm(x,i,j) and arm(y,j,i) for i,j in [(a,b),(b,a)]):
                continue
            if all(crosses(P, (x,y), (a,b,i)) for i in V - {a,b,x,y}):
                return order((u,v))
    return None


def pairings(T, boundary):
    """Every boundary-to-boundary path, then two complementary vertex sets."""
    owners = [[f for f in combinations(t, 3) if f in boundary] for t in T]
    adj = [[j for j, b in enumerate(T) if len(set(a) & set(b)) == 3] for a in T]
    can = defaultdict(set)
    for i, ends in enumerate(owners):
        if not ends:
            continue
        todo, seen = [(i, 1 << i)], set()
        while todo:
            u, m = todo.pop()
            if (u, m) in seen:
                continue
            seen.add((u,m))
            for a in ends:
                for b in owners[u]:
                    if a < b:
                        can[m].add((a,b))
            for v in adj[u]:
                if not m >> v & 1:
                    todo.append((v, m | 1 << v))

    all_cells = (1 << len(T)) - 1
    for m, pairs in can.items():
        if m & 1:
            for a,b in pairs:
                for c,d in can.get(all_cells ^ m, ()):
                    if len({a,b,c,d}) == 4:
                        yield tuple(sorted((a,b,c,d))), order(((a,b),(c,d)))


def test(P, T):
    chi = {t: sign(det(P, *t)) for t in combinations(range(len(P)), 4)}
    assert all(chi.values())
    bd = outer(T, chi)
    assert set(bd) == facets(P)
    assert len(T) == len(P)-3
    achieved = defaultdict(set)
    count = 0
    vol = sum(abs(det(P, 0, *f)) for f in bd)
    for t in fillings(chi, bd):
        assert sum(abs(det(P, *c)) for c in t) == vol
        count += 1
        for m, r in pairings(t, bd):
            achieved[m].add(r)
    hist = Counter()
    for m in combinations(sorted(bd), 4):
        matchings = achieved[m]
        predicted = rigid_pair(P, T, m)
        assert matchings and ((len(matchings) == 1) == (predicted is not None)), (P,T,m)
        if predicted:
            assert matchings == {predicted}
        hist[len(matchings)] += 1
    return count, hist


def stacked(n, seed):
    """Make an integer hull by exact, arbitrarily shallow stacking."""
    P = [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
    T = [(0,1,2,3)]
    rand = random.Random(seed)
    while len(P) < n:
        bd = sorted(facets(P))
        face = rand.choice(bd)
        i = next(j for j in range(len(P)) if j not in face)
        m = 64
        while True:
            w = [m*rand.randint(1, 12) for _ in face]
            q = tuple(sum(coef*P[j][r] for j,coef in zip(face,w))-P[i][r] for r in range(3))
            W = [tuple((sum(w)-1)*x for x in p) for p in P] + [q]
            v = len(P)
            if (all(det(W,*t,v) for t in combinations(range(v),3))
                   and all(f == face or det(W,*f,v)*det(W,*f,next(x for x in range(v)
                            if x not in f)) > 0 for f in bd)):
                T.append(face+(v,))
                P = W
                break
            m *= 2
    return P,T


def audit():
    sizes, hist = Counter(), Counter()
    for n, trials in [(5,1),(6,6),(7,14),(8,10)]:
        for j in range(trials):
            count, observations = test(*stacked(n,j))
            sizes[n] += count
            hist.update(observations)
    print("Four contacts on 31 GP inputs, fillings by order", sorted(sizes.items()))
    print("Marked tests by number of attainable pairings", sorted(hist.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    audit()
