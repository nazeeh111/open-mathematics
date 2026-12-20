"""Exercise the paired-hexagon reduction on plane Eulerian graphs.

The source is specified by its dual. A vertex of the source corresponds
to a cyclic row of the dual. The output includes ordinary cycles with a
common root turn, and, on a positive example, a constrained cycle.
"""
from functools import cache
from itertools import product

from piece import (K, ROOT, MARKS, HALF, key, graph, split,
                   sphere, sides, cycles, checked_orders)


def cycle_ok(F, seq):
    assert sorted(seq) == list(range(len(F)))
    assert all(len(set(F[u]) & set(F[v])) == 2 for u,v in sides(seq))


def crossed(F, seq):
    cycle_ok(F,seq)
    return {key(*(set(F[u]) & set(F[v]))) for u,v in sides(seq)}


def rotate(seq, root):
    j = seq.index(root)
    return seq[j:]+seq[:j]


def order(rows, links):
    """Trace a single spanning cycle through the indicated node pairs."""
    A = [[] for _ in range(rows)]
    for i,j in links:
        A[i].append(j)
        A[j].append(i)
    assert all(len(set(row)) == len(row) == 2 for row in A)
    route = [0,min(A[0])]
    while True:
        t, = set(A[route[-1]])-{route[-2]}
        if t == 0:
            break
        route.append(t)
        assert len(route) <= rows
    return route if len(route) == rows else None


@cache
def templates():
    ordinary, good, expanded = {}, {}, {}
    for (miss,bad), rows in checked_orders(K,ROOT,MARKS).items():
        ordinary[miss] = rows[0]
        if bad == "0000":
            good[miss] = rows[0]
    for (miss,_),rows in checked_orders(split(K,MARKS),ROOT).items():
        expanded[miss] = rows[0]
    assert set(ordinary) == set(expanded) == {9,11,29}
    assert set(good) == {11,29}
    return ordinary, good, expanded


def attach(base, seam, root, free, solution):
    """Substitute the 20-site sphere at each marked triangle.

    seam maps an index of a triangle to its distinguished side. The
    ordinary order need not meet any constraint.
    """
    sphere(base)
    cycle_ok(base,free)
    assert root not in seam
    marks, record, F = [], {}, []
    n = max(map(max,base))+1
    for i,t in enumerate(base):
        if i not in seam:
            record[i] = len(F)
            F.append(t)
            continue
        y,z = seam[i]
        x, = set(t)-{y,z}
        m = {1:y,10:z,11:x}
        for v in range(20):
            if v not in m:
                m[v] = n
                n += 1
        mapping = {}
        for j,tri in enumerate(K):
            if j != ROOT:
                mapping[j] = len(F)
                F.append(tuple(m[v] for v in tri))
        for row in MARKS:
            marks.append(tuple(m[v] for v in row))
        record[i] = mapping,m

    F = sphere(F)
    T = split(F,marks)
    root_new = record[root]
    assert set(T[root_new]) == set(F[root_new]) == set(base[root])
    near = graph(K)[1][ROOT]
    def splice(seq, form):
        cycle_ok(base,seq)
        result = []
        for pos,i in enumerate(seq):
            if i not in seam:
                result.append(record[i])
                continue
            mapping,m = record[i]
            by_side = {key(*(m[u] for u in set(K[ROOT]) & set(K[j]))):j for j in near}
            def neighbor(k):
                return by_side[key(*(set(base[i]) & set(base[k])))]
            first,last = neighbor(seq[pos-1]), neighbor(seq[(pos+1)%len(seq)])
            skip, = set(near)-{first,last}
            path = templates()[form][skip][1:]
            if path[0] != first:
                path = path[::-1]
            assert path[0] == first and path[-1] == last
            j = sorted(seam).index(i)
            result.extend(mapping[b] if b < len(K) else
                          len(F)+8*j+(b-len(K)) for b in path)
        result = rotate(result,root_new)
        if form == 2:
            cycle_ok(T,result)
        else:
            cycle_ok(F,result)
        return result

    plain = splice(free,0)
    outer = splice(free,2)
    routed = None if solution is None else splice(solution,1)
    if routed is not None:
        a = crossed(F,routed)
        assert all(key(x,u) in a or key(x,v) in a for x,u,_,_,v in marks)
        assert a & {key(*e) for e in sides(F[root_new])} == \
            crossed(T,outer) & {key(*e) for e in sides(T[root_new])}
    return dict(K=F,T=T,marks=marks,root=root_new,plain=plain,
                outer=outer,routed=routed)


def theta(k):
    """Use two forcing pieces for a yes instance and three for a no."""
    assert k in (2,3)
    base = []
    for i in range(3):
        j = (i+1)%3
        rim = [3,5+2*i,6+2*i,4,6+2*j,5+2*j]
        base.extend((i,u,v) for u,v in sides(rim))
    root = 3
    targets = [(5+2*i,6+2*i) for i in range(3)]
    seam = {1+6*i:e for i,e in enumerate(targets[:k])}
    all_cycles = list(cycles(graph(base)[1],root))
    def hit(seq):
        used = crossed(base,seq)
        return tuple(int(key(*e) in used) for e in targets)
    assert len(all_cycles) == 20 and all(sum(hit(c)) in (0,2) for c in all_cycles)
    direct = next(c for c in all_cycles if hit(c)==(0,0,0) and 2 not in {c[1],c[-1]})
    good = next((c for c in all_cycles if sum(hit(c)[:k])==k and 2 not in {c[1],c[-1]}),None)
    assert (good is None) == (k==3)
    return attach(base,seam,root,direct,good)


def replace(rims, *, search=False):
    """Input consists of the oriented face boundaries of J*. Its sites
    must use two disjoint palettes on alternating positions, up to rotation.
    """
    n = max(map(max,rims))+1
    face = {(a,b):i for i,row in enumerate(rims) for a,b in sides(row)}
    assert len(face) == sum(map(len,rims))
    assert all((b,a) in face for a,b in face)
    edges = sorted(e for e in face if e[0]<e[1])
    vertex = {i:n+i for i in range(len(rims))}
    d = n+len(rims)
    patch, group, seam, base = {}, {}, {}, []
    loc = {}
    for i,(y,z) in enumerate(edges):
        u,v = d,d+1
        d += 2
        across = (face[y,z],face[z,y])
        group[i] = across
        for side,f in enumerate(across):
            x = vertex[f]
            w,e,h = d,d+1,d+2
            d += 3
            ids = list(range(len(base),len(base)+9))
            patch[i,f] = ids
            base += [(y,u,w),(u,v,w),(v,z,w),(z,w,e),(z,x,e),
                     (x,e,h),(x,y,h),(y,h,w),(e,h,w)]
            seam[ids[2 if side else 0]] = (v,z) if side else (y,u)
            loc[f,y] = loc.get((f,y),[])+[ids[6]]
            loc[f,z] = loc.get((f,z),[])+[ids[4]]
    sphere(base)
    outer = [tuple(a) for a in loc.values()]
    assert all(len(x) == 2 for x in outer)
    root = patch[0,group[0][0]][1]

    # A spanning tree, starting with the root edge.
    block = list(range(len(rims)))
    tree = []
    for i,(f,g) in group.items():
        if block[f] != block[g]:
            tree.append(i)
            block = [block[g] if b == block[f] else b for b in block]
    assert len(set(block)) == 1 and tree[0] == 0

    def traverse(choices=None):
        arcs = []
        if choices is None:
            arcs.extend(outer)
        else:
            for f,row in enumerate(rims):
                arcs += [tuple(loc[f,v]) for v in row[choices[f]::2]]
        picked = set().union(*map(set,arcs))
        for i,(f,g) in group.items():
            A,B = patch[i,f],patch[i,g]
            for part,side in [(A,"A"),(B,"C")]:
                if choices is None:
                    code = "T" if i in tree else "N"
                else:
                    assert (part[4] in picked) != (part[6] in picked)
                    code = side+("R" if part[4] in picked else "L")
                for path in HALF[code]:
                    arcs.extend((part[u],part[v]) for u,v in zip(path,path[1:]))
            vertical = (0,1,2) if choices is not None else ((0,1) if i in tree else ())
            arcs.extend((A[r],B[r]) for r in vertical)
        out = order(len(base),arcs)
        if out:
            assert {out[out.index(root)-1],out[(out.index(root)+1)%len(out)]} == {
                patch[0,group[0][0]][2],patch[0,group[0][1]][1]}
        return out

    direct = traverse()
    assert direct
    if not search:
        return None, attach(base,seam,root,direct,None)
    # Only the tests search for a satisfying assignment. Building the reduction
    # and the ordinary orders uses no search on the source.
    hits = [seq for c in product(range(2),repeat=len(rims)) if (seq:=traverse(c))]
    return len(hits), attach(base,seam,root,direct,hits[0] if hits else None)


# Duals of the octahedron and of the Eulerian plane multigraph
# with three pairs of vertices and three parallel edges on each pair.
CUBE = [[0,3,2,1],[4,5,6,7],[0,1,5,4],[1,2,6,5],[2,3,7,6],[3,0,4,7]]
THETA = [[0,2+2*i,3+2*i,1,3+2*((i+1)%3),2+2*((i+1)%3)] for i in range(3)]


if __name__ == '__main__':
    for k in [2,3]:
        t = theta(k)
        print("short",k,"K",len(t["K"]),"T",len(t["T"]),"routed",bool(t["routed"]))
    for name,R in [("octahedron",CUBE),("three bundles",THETA)]:
        _,basic = replace(R)
        count,t = replace(R,search=True)
        assert all(basic[key] == t[key] for key in basic if key != "routed")
        print(name,"A-trails",count,"K",len(t["K"]),"T",len(t["T"]),"pairs",len(t["marks"]))
        assert (count>0) == (name=="octahedron")
