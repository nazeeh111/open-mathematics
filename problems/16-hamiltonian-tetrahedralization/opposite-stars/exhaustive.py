"""Direct enumeration on small members of the family.

No pole-edge, projection or mandatory-diagonal test prunes the search.
"""

from collections import defaultdict
from itertools import combinations
from family import Star, example, routes, X, Y


def fillings(star):
    start = star.shell(star.initial)
    target = star.volume(star.initial)
    tetra = set(star.values)
    assert all(star.values.values())
    circuit = []
    for q in combinations(star.V, 5):
        left = frozenset(v for i, v in enumerate(q)
                         if (-1)**i * star.sign(*(q[:i]+q[i+1:])) > 0)
        right = frozenset(q)-left
        assert sorted(map(len, (left,right))) == [2,3]
        circuit.append((left,right))

    # The two parts of every five-point circuit have intersecting hulls.
    for a, b in circuit:
        for i,j in ((a,b), (b,a)):
            if any(i.issubset(f) for f in start):
                tetra = {t for t in tetra if not j.issubset(t)}
    face = {t:tuple(star.faces(t)) for t in tetra}
    candidates = {t for t in tetra if all(start.get(f, s)==s for f,s in face[t])}
    mates = {t:candidates-{t} for t in candidates}
    for a,b in circuit:
        u = [t for t in candidates if a.issubset(t)]
        v = [t for t in candidates if b.issubset(t)]
        for t in u:
            mates[t].difference_update(v)
        for t in v:
            mates[t].difference_update(u)

    owners = defaultdict(set)
    for t in candidates:
        for f,s in face[t]:
            owners[f,s].add(t)

    def extend(used, valid, need):
        if not need:
            assert star.shell(used)==start and star.volume(used)==target
            yield used
            return
        choices = min((owners[x] & valid for x in need.items()), key=len)
        for t in sorted(choices):
            now = need.copy()
            for f,s in face[t]:
                if f in now:
                    if now.pop(f)!=s:
                        break
                elif f in start:
                    break
                else:
                    now[f] = -s
            else:
                yield from extend(used+(t,), valid & mates[t], now)
    yield from extend((), candidates, start)


def count(k, extra):
    s = Star(example(k,extra))
    s.hull()
    total = zero = successful = 0
    for mesh in fillings(s):
        total += 1
        if not any(t[:2]==(X,Y) for t in mesh):
            zero += 1
        ways = routes(mesh, (s.rim[0],s.rim[-1]))
        if ways:
            assert ways == 1
            successful += 1
            witness = set(mesh)
    assert successful == 1
    assert witness == s.construct(s.sections()[1])[0]
    assert zero == 3**k
    return len(s.rim), total, zero, successful


if __name__ == "__main__":
    print("rim  fillings  without XY  successful")
    for k, e in ((1,0),(1,1),(1,2),(2,0),(2,1),(2,2)):
        print(*count(k,e), flush=True)
