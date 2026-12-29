"""Independent audit of the exterior matching on a doubly capped octahedron.

Python 3.10+ with asserts. Integer determinants, no third-party programs.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O")

LABELS = "ABCabcUV"
PAIRS = {"AB": ("UAB", "ABc"), "AC": ("UAC", "ACb"), "BC": ("UBC", "BCa"),
         "ab": ("Vab", "abC"), "ac": ("Vac", "acB"), "bc": ("Vbc", "bcA")}
ALL = list(map("".join, combinations(sorted(LABELS), 4)))
RIM = ["Aa", "Bb", "Cc"]
JUMP = ("AB AaBc ac Vabc bc Aabc AaBb ABbC AC UABC BC aBbC ab").split()


def key(x):
    return "".join(sorted(x))


def sub(x, k):
    return [key(t) for t in combinations(x, k)]


def det(P, letters):
    p, *q = [P[x] for x in letters]
    x, y, z = [[a-b for a, b in zip(t,p)] for t in q]
    return sum(x[i] * (y[(i+1)%3]*z[(i+2)%3] - y[(i+2)%3]*z[(i+1)%3])
               for i in range(3))


def high(P):
    out = {}
    for f in sub(LABELS, 3):
        w = [det(P, f + q) for q in LABELS if q not in f]
        if min(w) >= 0 or max(w) <= 0:
            assert all(w), (f, w)
            out[f] = -1 if max(w)<0 else 1
    assert set(out) == {key(z) for p in PAIRS.values() for z in p}
    return out


def pierce(P, edge, face):
    # The strict 2+3 circuit test also works with other coplanar sites.
    seq = edge + face
    coeff = [(-1)**j * det(P, seq[:j] + seq[j+1:]) for j in range(5)]
    return all(coeff) and coeff[0]*coeff[1]>0 and all(v*coeff[0]<0 for v in coeff[2:])


def verify_mesh(P, mesh, out):
    assert len(set(mesh)) == len(mesh)
    trace = defaultdict(list)
    for t in mesh:
        assert len(set(t)) == 4 and det(P,t)
        for f in sub(t,3):
            extra, = set(t) - set(f)
            trace[f].append(1 if det(P,f+extra) > 0 else -1)
    assert {f:v[0] for f,v in trace.items() if len(v)==1} == out
    assert all(len(v)==1 or sorted(v)==[-1,1] for v in trace.values())
    total = sum(abs(det(P,t)) for t in mesh)
    hull = sum(abs(det(P, f+"A")) for f in out if "A" not in f)
    assert total == hull
    # Strict interior overlap is excluded by signed boundary and positivity.
    # Independently reject all edge / triangle piercings and crossed edges.
    edges = {e for t in mesh for e in sub(t,2)}
    for e in edges:
        for f in trace:
            if set(e).isdisjoint(f):
                assert not pierce(P,e,f)
    for e,d in combinations(edges,2):
        if set(e).isdisjoint(d) and det(P,e+d)==0:
            q = next(x for x in LABELS if x not in e+d and det(P,e+d[0]+x))
            def opposite(a,b):
                return det(P,a+b[0]+q)*det(P,a+b[1]+q) < 0
            assert not (opposite(e,d) and opposite(d,e))


def graph(mesh):
    G = {v:set() for v in list(mesh)+list(PAIRS)}
    def edge(i,j):
        G[i].add(j)
        G[j].add(i)
    for i,j in combinations(mesh,2):
        if len(set(i)&set(j))==3:
            edge(i,j)
    for x,p in PAIRS.items():
        for f in p:
            t, = [t for t in mesh if set(f)<=set(t)]
            edge(x,t)
    return G


def route(G):
    # Recursive extension, no endpoint restrictions.
    @lru_cache(None)
    def possible(u,seen):
        return len(seen)==len(G) or any(possible(v,seen|{v}) for v in G[u]-seen)
    return any(possible(u,frozenset({u})) for u in G)


def chambers(P):
    out = high(P)
    active = {k:v for k,v in out.items()}
    tet = {t:{f:(1 if det(P, f+next(iter(set(t)-set(f))))>0 else -1)
              for f in sub(t,3)} for t in ALL if det(P,t)}
    options = defaultdict(set)
    for t,sig in tet.items():
        for q in sig.items():
            options[q].add(t)

    def grow(old, open_faces, closed):
        if not open_faces:
            yield tuple(sorted(old))
            return
        for t in sorted(min((options[k]-old for k in open_faces.items()),key=len)):
            if closed & tet[t].keys():
                continue
            new = open_faces.copy()
            if any(f in new and new[f]!=sign for f,sign in tet[t].items()):
                continue
            removed = set(tet[t]) & new.keys()
            for f,sign in tet[t].items():
                if f in removed:
                    del new[f]
                else:
                    new[f] = -sign
            yield from grow(old|{t},new,closed|removed)
    return list(grow(set(), active, set()))


def congruent():
    # Enumerate the twelve proposed two-loss configurations.
    def words(x):
        return set(map(key,x.split()))
    upper = [words("UABC AaBC"),words("UABa UACa UBCa")]
    middle = words("AaBc AabC")
    result = set()
    for up,down in product(upper,repeat=2):
        low = {key(s.swapcase().replace("u","V")) for s in down}
        for perm in ["ABC","BCA","CAB"]:
            T = str.maketrans("ABCabc",perm+perm.lower())
            result.add(tuple(sorted(key(s.translate(T)) for s in up|middle|low)))
    assert len(result)==12
    return result


def capacity_check(P):
    # Exact enumeration on several concurrent inputs.
    all_meshes = chambers(P)
    assert len(set(all_meshes)) == len(all_meshes)
    assert all(not det(P,x+y) for x,y in combinations(RIM,2))
    out = high(P)
    for tri in LABELS[:6]:
        X = tri.swapcase()
        u = "U" if tri.isupper() else "V"
        BC = "".join(t for t in LABELS[:6] if t.isupper()==tri.isupper() and t!=tri)
        for z in set(LABELS)-set(u + X + BC):
            assert pierce(P, u+X, BC+z)
    lost = Counter()
    left = set()
    for mesh in all_meshes:
        verify_mesh(P,mesh,out)
        G = graph(mesh)
        losses = 12-sum(min(2,len(G[t]&set(PAIRS))) for t in mesh)
        lost[losses] += 1
        assert not route(G)
        if losses<=2:
            assert losses==2
            left.add(mesh)
            assert not any(set('UV')<=set(t) for t in mesh)
    assert left == congruent(), (len(left), left-congruent(), congruent()-left)
    print(len(all_meshes), "mesh lists, losses", sorted(lost.items()),
          "and exactly the twelve stated two-loss cases")
    return tuple((det(P,"UV"+e)>0)-(det(P,"UV"+e)<0) for e in RIM)


def positive_check(P):
    out = high(P)
    assert pierce(P,"Bb","AaC")
    mesh = [key(s) for s in JUMP if len(s)==4]
    verify_mesh(P,mesh,out)
    G = graph(mesh)
    walk = list(map(key,JUMP))
    assert set(walk)==set(G) and len(walk)==len(G)
    assert all(v in G[u] for u,v in zip(walk,walk[1:]))
    assert route(G)
    print("skew case checked for", P["b"], "with order", " ".join(JUMP))


if __name__ == "__main__":
    central = {"A":(100,0,0), "B":(0,100,0), "C":(0,0,100),
               "a":(-100,0,0), "b":(0,-100,0), "c":(0,0,-100),
               "U":(40,40,40)}
    profiles = set()
    for v in [(40,40,40),(38,38,42),(36,40,44)]:
        for t in sorted(set(permutations(v))):
            profiles.add(capacity_check(central | {"V":tuple(-x for x in t)}))
    assert len(profiles)==10
    uneven = central | {"a":(-89,0,0), "b":(0,-112,0), "c":(0,0,-91),
                        "U":(43,39,36), "V":(-41,-37,-38)}
    capacity_check(uneven)
    for base in [central|{"V":(-40,-40,-40)},uneven]:
        positive_check(base|{"b":(0,-100,4)})
        positive_check(base|{"b":(3,-105,2)})
