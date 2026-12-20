"""Check the finite certificate using only the JSON instance and Python's integers."""
from collections import Counter, defaultdict
from functools import cmp_to_key
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Checks require Python assertions enabled')

HERE = Path(__file__).resolve().parent


def sub(a, b):
    return a[0]-b[0], a[1]-b[1], a[2]-b[2]


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def orient(a, b, c, d):
    return dot(cross(sub(b,a), sub(c,a)), sub(d,a))


def boundary(x, faces):
    """Certify strict supports, extremality, completeness and twice-covered edges."""
    assert all(len(p) == 3 and all(type(t) is int for t in p) for p in x)
    assert len(set(x)) == len(x) and len(faces) == 2*len(x)-4
    assert len(set(faces)) == len(faces)
    assert set().union(*faces) == set(range(len(x)))
    edges = Counter()
    for f in faces:
        assert len(f) == 3
        a,b,c = [x[i] for i in sorted(f)]
        n = cross(sub(b,a), sub(c,a))
        d = dot(a,n)
        vals = [dot(n,p)-d for i,p in enumerate(x) if i not in f]
        assert min(vals) > 0 or max(vals) < 0, sorted(f)
        edges.update(combinations(sorted(f), 2))
    assert set(edges.values()) == {2}
    return set(edges)


def cells(x, fs, loop):
    """Use oriented faces and exact volume. Test the closing contact too."""
    assert len(set(loop)) == len(loop)
    assert all(len(c & v) == 3 for c,v in zip(loop, loop[1:] + loop[:1]))
    volume, incidence = 0, defaultdict(list)
    for c in loop:
        assert len(c) == 4
        for v in c:
            f = c-{v}
            s = orient(*(x[j] for j in sorted(f)), x[v])
            assert s != 0
            incidence[f].append(s)
        volume += abs(s)
    assert {f for f in incidence if len(incidence[f]) == 1} == set(fs)
    assert all(len(t) == 1 or (len(t) == 2 and t[0]*t[1] < 0)
               for t in incidence.values())
    assert volume == sum(abs(orient(*(x[j] for j in f),x[0])) for f in fs)
    return len(incidence) - len(fs)


def links(loop, sides):
    """The tetrahedra around every edge form a single interval or circle."""
    around = defaultdict(list)
    for c in loop:
        for e in combinations(sorted(c),2):
            around[e].append(tuple(c-set(e)))
    for edge, pairs in around.items():
        nbr = defaultdict(set)
        for a,b in pairs:
            nbr[a].add(b)
            nbr[b].add(a)
        assert sum(map(len,nbr.values())) == 2*len(pairs)
        assert all(len(ns) in (1,2) for ns in nbr.values())
        assert sum(len(ns)==1 for ns in nbr.values()) == (2 if edge in sides else 0)
        todo = [next(iter(nbr))]
        seen = set()
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(nbr[u])
        assert seen == set(nbr)
    assert len(around) == 3217
    print(len(around), 'connected edge links')


def obstruction(data):
    """Independent path enumeration. Only prune disconnected unused sets."""
    x = list(map(tuple, data['points']))
    fs = list(map(frozenset, data['faces']))
    assert len(x) == 21 and fs[0] == {0,1,2}
    sides = boundary(x,fs)
    assert x[0] == (0,0,0) and x[1][1:] == (0,0) and x[2][0] == x[2][2] == 0
    assert x[1][0] == x[2][1] > 0
    assert all(min(a,b,c)>0 and a+b < x[1][0] for a,b,c in x[3:])
    assert not any(all(e in sides for e in combinations(q,2))
                   for q in combinations(range(21),4))
    options = set()
    for key, walk in data['routes'].items():
        apex = int(key)
        assert walk[0] == 0
        assert sorted(walk) == [i for i,f in enumerate(fs) if apex not in f]
        loop = [fs[i] | {apex} for i in walk]
        cells(x,fs,loop)
        options.add(frozenset(fs[0]&c for c in (loop[-1],loop[1])))
    assert len(options) == 2 and all(len(q)==2 and all(len(t)==2 for t in q)
                                     for q in options)
    adj = [sum(1 << j for j,g in enumerate(fs) if len(g & f) == 2) for f in fs]
    assert all(m.bit_count() == 3 for m in adj)
    calls = 0

    def visit(last, rest):
        nonlocal calls
        calls += 1
        if not rest:
            return int(bool(adj[last] & 1))
        flood = front = rest & -rest
        while front:
            bit = front & -front
            more = adj[bit.bit_length()-1] & rest & ~flood
            flood |= more
            front = front ^ bit | more
        if flood != rest:
            return 0
        count = 0
        choices = adj[last] & rest
        while choices:
            v = choices & -choices
            count += visit(v.bit_length()-1, rest ^ v)
            choices -= v
        return count

    assert visit(0, (1 << 38)-2) == 0 and calls == 233274
    print('Cap: 38 strict facets, two cyclic pulls, no Hamiltonian cycle in', calls, 'DFS calls')
    return fs


def test_panel(x, fs, projected, disks, template, sides):
    local = sorted(set().union(*map(set,disks)))
    assert len(local) == len(projected) == 19*len(disks)+2
    chart = dict(zip(local, projected))
    cuts = {a:t[0] for a,t in chart.items()}
    assert len(set(cuts.values())) == len(chart)
    assert all(len(a)==3 and all(type(n) is int for n in a) for a in projected)
    # UVW are the corners. The seven triangular bases all straddle the cut.
    d,e,f = local[:3]
    level = cuts[e] // 10
    assert cuts[d] < cuts[f] < level < cuts[e]
    assert level not in cuts.values()
    assert disks[0][0] == d and disks[-1][2] == f
    assert all(first[2] == second[0] for first,second in zip(disks,disks[1:]))
    negative = [row[0] for row in disks]+[f]
    assert len(set(negative)) == len(disks)+1 and max(cuts[i] for i in negative) < level
    assert all(row[1] == e for row in disks)
    outer = set(negative+[e])
    assert len(set(local)-outer) == 18*len(disks)
    all_edges = set()
    for row in disks:
        assert len(row) == len(set(row)) == 21
        assert set(row[3:]).isdisjoint(outer)
        assert all(max(cuts[i] for i in negative) < cuts[k] < cuts[e] for k in row[3:])
        region = [frozenset(row[i] for i in f) for f in template[1:]]
        assert set(region) <= fs
        incid = Counter(t for r in region for t in combinations(sorted(r),2))
        assert {k for k,v in incid.items() if v==1} == set(combinations(sorted(row[:3]),2))
        assert all(v in (1,2) for v in incid.values())
        # Each covered triangular face forces a missed interior edge if missed.
        for tri in region:
            v = next(u for u in tri if u in row[3:])
            assert all(t in row for edge in sides if v in edge for t in edge)
        all_edges.update(incid)
    local_vertices = set(local)
    roof = [g for g in fs if g <= local_vertices]
    rim_inc = Counter(edge for g in roof for edge in combinations(sorted(g), 2))
    assert {t for t,c in rim_inc.items() if c == 1} == {(d,e),(e,f),(d,f)}
    assert all(c in (1,2) for c in rim_inc.values())
    assert all(e not in g for g in roof if g <= outer)
    assert len(roof) == 2*len(local)-5
    # Projection and hull orientations agree up to one common sign.
    signs = set()
    total = 0
    for g in roof:
        a,b,c = sorted(g)
        area = cross(sub(chart[b],chart[a]), sub(chart[c],chart[a]))[2]
        total += abs(area)
        s = orient(x[a],x[b],x[c],x[1])*area
        assert s != 0
        signs.add(s>0)
    assert len(signs) == 1
    tri = cross(sub(chart[e],chart[d]), sub(chart[f],chart[d]))[2]
    assert total == abs(tri)
    # Compare the same total order in each transverse plane.
    outside = sorted(set(range(len(x)))-set(local))
    directed = [tuple(sorted(t,key=cuts.get)) for t in sorted(all_edges)]
    i,j = directed[0]
    assert len(outside) == 683
    def cmp(a,b):
        return orient(x[i],x[j],x[a],x[b])
    order = sorted(outside,key=cmp_to_key(cmp))
    pairs = list(zip(order,order[1:]))
    for i,j in directed:
        assert all(cmp(a,b)<0 for a,b in pairs), (i,j, [(a,b) for a,b in pairs if cmp(a,b)>=0][:6])
    # Extremality of each edge puts all projected rays into one open semicircle.
    return set(local), len(directed)*len(pairs)


def main():
    source = json.loads((HERE/'narrow.json').read_text())
    template = obstruction(source['patch'])
    x = list(map(tuple,source['points']))
    fs = set(map(frozenset,source['facets']))
    assert len(x) == 818 and len(fs) == len(source['facets'])
    sides = boundary(x,fs)
    loop = list(map(frozenset,source['cycle']))
    assert len(loop) == 1584 and len(fs) == 1632
    inner = cells(x,fs,loop)
    assert inner == 2352
    print(len(x), 'points,', len(fs), 'support planes,', len(loop), 'positive cells,',
          inner, 'internal face checks')
    links(loop, sides)
    assert len(source['disks']) == 6
    used = set()
    comparisons = 0
    for panel in source['disks']:
        assert len(panel) == 7
        s, count = test_panel(x,fs,source['chart'],panel,template,sides)
        assert s.isdisjoint(used)
        used |= s
        comparisons += count
    assert comparisons == 1608156
    print(comparisons, 'adjacent-rank inequalities')
    for k in range(1,6):
        print(k, 'marks imply at least', (6-k)*(8-k), 'endpoint slots')


if __name__ == '__main__':
    main()
