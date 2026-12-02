"""Finite boundary check for two hubs with three common neighbors."""
from itertools import combinations, product
from pilot import accepts_constraints, named_constraints

ids = range(3)
palette = range(6)
base = tuple(ids)


def core(ends):
    return [(i, 5+j) for i,j in enumerate(ends)] + [(i, 3+h) for i in ids for h in range(2)]


def internal_words(ends):
    constraints = named_constraints(core(ends))
    return [w for w in product(palette, repeat=6) if accepts_constraints(constraints, base+w)]


def available(ends, i):
    return [frozenset(s) for k in range(4-ends.count(ends[i]))
            for s in combinations(set(palette)-{j for j in ids if ends[j]==ends[i]},k)]


def coherent(f, ends):
    return all((ends[i]!=ends[j] or f[i]==f[j]) and not (i in f[j] and j in f[i])
               for i,j in combinations(ids,2))


def safe(w, flanks):
    return all(w[2*i+h] not in flanks[i] or (w[2*i+h] in ids and i not in w[h::2])
               for i in ids for h in range(2))


def check(ends):
    words = internal_words(ends)
    remaining = [f for f in product(*(available(ends,i) for i in ids)) if coherent(f,ends)]
    total = len(remaining)
    # Reuse a successful word on each subsequent profile it covers.
    candidates = []
    while remaining:
        w = next((w for w in words if safe(w, remaining[0])), None)
        if w is None:
            f = remaining.pop(0)
            assert f[0]==f[1]==f[2] and len(f[0])==2 and f[0].isdisjoint(ids)
        else:
            candidates.append(w)
            remaining = [f for f in remaining if not safe(w, f)]
    print(ends, 'profiles', total, 'certificate words', len(candidates))
    return candidates


def special_checks():
    constraints = named_constraints(core(base))
    for stubs, word, inactive in [
        (base, (4,5,2,0,5,1), ({4},set(),set())),
        ((0,0,0), (1,2,2,4,3,5), ({3,4},)*3),
        ((0,0,1), (1,2,2,3,5,4), ({3,4},)*3),
        (base, (1,3,2,4,0,5), ({3,4},)*3),
    ]:
        assert accepts_constraints(constraints, stubs+word)
        assert all(word[2*i+h] not in {3,4} or
                   (word[2*i+h] in inactive[i] and stubs[i] not in word[h::2])
                   for i in ids for h in (0,1))


def diamond_checks():
    edges = [(4,0),(5,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    constraints = named_constraints(edges)
    for q in (0,1):
        good = [w for w in product(palette, repeat=5)
                if accepts_constraints(constraints, (0,q)+w)]
        for a in combinations(set(palette)-{0},2):
            for b in combinations(set(palette)-{q},2):
                assert any(set(w[:2]).isdisjoint(a) and set(w[2:4]).isdisjoint(b)
                           for w in good)


if __name__ == '__main__':
    diamond_checks()
    for ends in ((0,1,2),(0,0,1),(0,0,0)):
        words = check(ends)
        print('base-six codes:', [sum(c*6**k for k,c in enumerate(w)) for w in words])
    special_checks()
