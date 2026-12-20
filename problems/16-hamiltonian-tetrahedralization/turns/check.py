"""Independent integer checks of the seam examples, including pairwise intersections."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from json import loads
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use an interpreter with assertions enabled.")


def inspect(row):
    p = row["points"]
    assert all(len(v) == 3 and all(type(x) is int for x in v) for v in p)
    assert len(set(map(tuple,p))) == len(p)
    pts = [v+[1] for v in p]
    perms = [(u,(-1)**sum(a>b for a,b in combinations(u,2)))
             for u in permutations(range(4))]

    @cache
    def det(*t):
        return sum(sign*prod(pts[i][j] for i,j in zip(t,u)) for u,sign in perms)

    def facets(vertices):
        ans = set()
        for t in combinations(sorted(vertices),3):
            a = {v:det(*t,v) for v in vertices}
            lo,hi = min(a.values()),max(a.values())
            assert lo < hi  # also excludes collinear triples
            if lo*hi == 0:
                ans.add(frozenset(i for i in a if not a[i]))
        for v in vertices:
            # The intersection of tight facets is a singleton.
            assert set.intersection(set(vertices),*(set(f) for f in ans if v in f)) == {v}
        return ans

    @cache
    def partition(s):
        # A minimal dependence has four coplanar points or five points
        # with no dependent four. Signed minors give its two parts.
        r = len(s)
        pad = ()
        if r == 4:
            if det(*s):
                return None
            h = next(i for i in range(len(p)) if det(*s[:3],i))
            pad = (h,)
        a = [(-1)**i*det(*(s[:i]+s[i+1:]+pad)) for i in range(r)]
        if 0 in a:
            return None
        assert all(sum(c*pts[v][k] for c,v in zip(a,s)) == 0 for k in range(4))
        pos = {v for v,c in zip(s,a) if c > 0}
        assert 2 <= len(pos) <= r-2
        return pos,set(s)-pos

    def mesh(vertices, data):
        hull = facets(vertices)
        cells = list(map(frozenset,data))
        assert len(set(cells)) == len(cells)
        assert set().union(*cells) == set(vertices)
        table = defaultdict(list)
        total = 0
        for t in cells:
            assert len(t) == 4 and det(*sorted(t))
            total += abs(det(*sorted(t)))
            for i in t:
                table[t-{i}].append(det(*sorted(t-{i}),i))
        assert all(len(a)==1 or len(a)==2 and a[0]*a[1]<0 for a in table.values())
        bd = {t for t in table if len(table[t])==1}
        assert all(sum(t <= f for f in hull)==1 for t in bd)
        for f in hull:
            assert 3 <= len(f) <= 4
            triangles = [t for t in bd if t <= f]
            assert len(triangles) == len(f)-2
            if len(f) == 4:
                s,t = triangles
                i,j = sorted(s&t)
                a, = s-t
                b, = t-s
                u = next(x for x in vertices if x not in f)
                assert det(i,j,a,u)*det(i,j,b,u) < 0
        assert total == sum(abs(det(*sorted(t),min(vertices))) for t in bd)
        for a,b in combinations(cells,2):
            for k in [4,5]:
                for q in combinations(sorted(a|b),k):
                    disjoint = partition(q)
                    if disjoint:
                        e,f = disjoint
                        assert not (e <= a and f <= b or f <= a and e <= b)
        assert all(len(a&b)==3 for a,b in zip(cells,cells[1:]))
        return cells,hull,bd

    n = len(p)-3
    apex = n-1
    seam = frozenset({0,1,apex})
    small = set(range(n))
    large = set(range(len(p)))
    base = list(map(frozenset,row["disk"]))
    rim = [frozenset({i,(i+1)%6,apex}) for i in range(6)]
    sphere = base+rim
    assert len(set(sphere))==len(sphere)==2*n-4
    turns = row["cycle"]
    assert sorted(turns) == list(range(len(sphere)))
    order = [sphere[i] for i in turns]
    assert order[0]==seam
    assert all(len(a&b)==2 for a,b in zip(order,order[1:]+order[:1]))
    assert all(apex not in t for t in base)
    edge = Counter(frozenset(e) for t in base for e in combinations(t,2))
    assert {e for e in edge if edge[e]==1} == {e-{apex} for e in rim}
    assert set(edge.values())=={1,2}
    for v in range(apex):
        assert sum(v in e for e in edge)%2 == 0
    chords = {i for i in range(6) if frozenset({i,(i+2)%6}) in edge}
    assert chords == (set() if row["name"]=="annulus" else {0,3})

    host,hh,hb = mesh(set(seam)|{n,n+1,n+2},row["host"])
    assert host[1]==seam|{n} and len(host)==3 and seam in hh
    omitted, = {frozenset(e) for e in combinations(seam,2)} - {
        host[0]&seam,host[2]&seam}
    assert omitted=={"left":{0,apex},"right":{1,apex},"spoke":{0,1}}[row["omitted"]]

    old = facets(small)
    assert seam in old
    assert all(det(*sorted(seam),i)*det(*sorted(seam),j)<0
               for i in small-seam for j in large-small)
    cells,hull,bd = mesh(large,row["path"])
    assert sum(len(f)==4 for f in hull)==1
    assert old | hh == hull | {seam}
    assert all(sum(set(e)<=f for f in hull)==2 for e in combinations(seam,2))
    assert bd == (hb | set(sphere)) - {seam}
    assert cells == host[:1]+[t|{n} for t in order[1:]]+host[2:]
    assert all(len(t&host[b])==3 for t,b in [(cells[1],0),(cells[-2],2)])
    return len(p),len(cells),len(hull)


if __name__ == "__main__":
    rows = loads((Path(__file__).parent/"seams.json").read_text())
    assert len(rows)==6
    assert {(r["name"],r["omitted"]) for r in rows} == {
        (a,b) for a in ("annulus","opposite") for b in ("left","right","spoke")}
    for sample in rows:
        print(sample["name"], sample["omitted"], inspect(sample))

    def rejected(row):
        try:
            inspect(row)
        except AssertionError:
            return True
        return False
    wrong = dict(rows[0],omitted="spoke")
    assert rejected(wrong)
    shuffled = rows[4]["path"].copy()
    shuffled[1],shuffled[2] = shuffled[2],shuffled[1]
    assert rejected(dict(rows[4],path=shuffled))
    print("wrong contact and reordered cells rejected")
