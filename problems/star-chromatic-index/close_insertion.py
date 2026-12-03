"""Six-color insertion test on first-flank choices. Vertices and parallel IDs distinct."""
from itertools import combinations, permutations, product
from pilot import accepts_constraints, direct_accepts, named_constraints

OLD = frozenset(range(5))
OPTIONS = list(permutations(OLD,2))  # retained flank, proposed spoke


def compatible(s,t):
    a,p = s
    b,q = t
    return p!=q and (a,b)!=(q,p)


OK = [sum(1<<j for j,t in enumerate(OPTIONS) if compatible(s,t)) for s in OPTIONS]


def mask_options(site):
    return sum(1<<i for i,(t,p) in enumerate(OPTIONS)
               if any(t==a and p not in far for a,far in site))


def first_reps(sites):
    def rename(site,p):
        return tuple(sorted((p[a],frozenset(p[t] for t in f)) for a,f in site))
    todo = set(sites)
    while todo:
        site = min(todo,key=lambda s: tuple((a,tuple(sorted(f))) for a,f in s))
        yield site
        todo -= {rename(site,p) for p in permutations(range(5))}


def adjacent_options(mask):
    return [i for i in range(len(OPTIONS)) if mask>>i&1]


def third_mask(m1,m2):
    m3 = 0
    for i in adjacent_options(m1):
        for j in adjacent_options(m2 & OK[i]):
            m3 |= OK[i]&OK[j]
    return m3


def exceptions():
    pairs = list(map(frozenset,combinations(range(5),3)))
    sites = [((a,f),(b,g)) for a,b in combinations(range(5),2)
             for f in pairs for g in pairs if a in f and b in g
             and not (b in f and a in g)]
    masks = [(site,mask_options(site)) for site in sites]
    bad = []
    reps = list(first_reps(sites))
    for s in reps:
        for t,mt in masks:
            m = third_mask(mask_options(s),mt)
            for u,mu in masks:
                if not m & mu:
                    bad.append((s,t,u))
    assert len(sites)==270 and bad
    for row in bad:
        s,t,u = row
        assert s==t==u
        (a,f),(b,g) = s
        assert f-{a}==g-{b} and {a,b}.isdisjoint(f-{a})
    return len(reps),len(bad)


def restore_center(edges, old, ports):
    """Return a verified six-color repair from either finite rule, or None."""
    assert len(ports)==len(set(ports))==3 and set(old)<=OLD
    assert accepts_constraints(named_constraints(edges),old)
    center = 1+max([*ports,*(v for pair in edges for v in pair)])
    graph = edges+[(u,center) for u in ports]
    tests = named_constraints(graph)
    stars = [[e for e,uv in enumerate(edges) if u in uv] for u in ports]
    assert all(len(row)<=2 for row in stars)
    for changed in product(*([None,*row] for row in stars)):
        trial = list(old)
        for e in changed:
            if e is not None:
                trial[e] = 5
        for names in permutations(range(5),3):
            word = trial+list(names)
            if accepts_constraints(tests,word):
                return graph,word
    for i,j,k in permutations(range(3)):
        common = OLD-{old[e] for e in stars[i]+stars[j]}
        near = {v for e in stars[i] for v in edges[e]}
        for c,d in permutations(sorted(common),2):
            trial = [5 if x==c and (u in near or v in near) else x
                     for (u,v),x in zip(edges,old,strict=True)]
            spokes = [5]*3
            spokes[i],spokes[j] = c,d
            word = trial+spokes
            if accepts_constraints(tests,word):
                return graph,word
    return None


def obstructing_forest():
    edges,colors,ports = [],[],[]
    for j in range(3):
        root = 20*j
        ports.append(root)
        for a in (0,1):
            child = root+1+8*a
            edges.append((root,child))
            colors.append(a)
            for i,d in enumerate((2,3)):
                tip = child+1+2*i
                edges.extend([(child,tip),(tip,tip+1)])
                colors.extend([d,a])
    edges.append((70,71))
    colors.append(4)
    assert direct_accepts(edges,colors)
    graph = edges+[(u,80) for u in ports]
    tests = named_constraints(graph)
    rows = [[i for i,e in enumerate(edges) if u in e] for u in ports]
    for remove in product(*([None,*row] for row in rows)):
        z = colors.copy()
        for e in remove:
            if e is not None:
                z[e] = 5
        for p in permutations(range(6),3):
            assert not accepts_constraints(tests,z+list(p))
    # Move color 2 locally to 5 in the second component; use a vacant 4 at the first.
    z = [5 if 20<=u<40 and c==2 else c for (u,v),c in zip(edges,colors)]
    assert direct_accepts(graph,z+[4,2,5])


if __name__=='__main__':
    print('First-site orbits, exceptional rows:',exceptions())
    # New center lies on a single pentagon in the first cycle example.
    for lengths in ((3,4,5),(4,4,4)):
        n = sum(lengths)
        edges = [(i,(i+1)%n) for i in range(n)]
        graph,word = restore_center(edges,[i%3 for i in range(n)],
                                    [0,lengths[0],lengths[0]+lengths[1]])
        assert direct_accepts(graph,word)
    # The two parallel flank IDs at terminal 0 share a far end. Terminal 4
    # has one flank and terminal 10 is isolated.
    edges = [(0,1),(0,1),(1,2),(2,3),(3,4)]
    old = [0,4,1,2,3]
    graph, word = restore_center(edges, old, [0,4,10])
    assert direct_accepts(graph,word)
    assert sum(a!=b for a,b in zip(old,word)) <= 3
    obstructing_forest()
    print('First-flank-only control rejected; a second-level repair passed.')
