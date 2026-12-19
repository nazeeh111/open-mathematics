"""Make the rational polytope and the marked paths for the short tests."""
import argparse
import json
from math import gcd

from piece import HERE, sides, key, graph
from replace import theta


def harmonic(rot, weight):
    n = len(rot)
    M = [[0]*(n-1) for _ in range(n-3)]
    for i in range(3, n):
        t = M[i-3]
        for j in rot[i]:
            w = weight[i,j]
            t[i-3] += w
            if j >= 3:
                t[j-3] -= w
            if j in [1, 2]:
                t[n-4+j] += w
    # Fraction-free elimination of the interior stiffness matrix
    z = 1
    for i, row in enumerate(M):
        assert row[i] > 0
        for b in M[i+1:]:
            for j in range(i+1, n-1):
                t = row[i]*b[j] - row[j]*b[i]
                assert t % z == 0
                b[j] = t//z
            b[i] = 0
        z = row[i]
    pts = [(0,0), (z,0), (0,z)]+[None]*(n-3)
    for i in reversed(range(n-3)):
        r = M[i]
        out = []
        for k in [0,1]:
            d = r[n-3+k]*z - sum(r[j]*pts[j+3][k] for j in range(i+1,n-3))
            assert d % r[i] == 0
            out.append(d//r[i])
        pts[i+3] = tuple(out)
    assert len(set(pts)) == n
    for i in range(3,n):
        for k in [0,1]:
            assert not sum(weight[i,j]*(pts[i][k]-pts[j][k]) for j in rot[i])
    return pts


def is_flat(flat, i):
    return flat if isinstance(flat,bool) else flat[i]


def drawing(D, flat):
    T, r, sectors = (D[k] for k in ("T","root","marks"))
    n = max(map(max,T))+1
    h = n-len(sectors)
    ties = {key(x,h+i):i for i,(x,*_) in enumerate(sectors)}
    boundary = list(T[r])
    perm = boundary+[i for i in range(n) if i not in boundary]
    remap = {i:j for j,i in enumerate(perm)}
    links, _ = graph(T)
    G = [[] for i in range(n)]
    for v,w in links:
        G[remap[v]].append(remap[w])
        G[remap[w]].append(remap[v])
    scale = 1
    while True:
        def stress(a,b):
            edge = key(a,b)
            return int(not is_flat(flat,ties[edge])) if edge in ties else scale
        weights = {(i,j): stress(perm[i],perm[j]) for i,row in enumerate(G) for j in row}
        pts = harmonic(G,weights)
        common = gcd(*(c for t in pts for c in t))
        xy = [(pts[remap[i]][0]//common, -pts[remap[i]][1]//common) for i in range(n)]

        def area(a,b,c):
            x,y = xy[a]
            u,v = xy[b]
            s,t = xy[c]
            return (u-x)*(t-y)-(s-x)*(v-y)

        assert area(*T[r]) < 0 and all(area(*row)>0 for f,row in enumerate(T) if f!=r)
        if all(area(a,b,x)*area(a,b,h+i)<0 for i,(x,a,_,_,b) in enumerate(sectors)):
            break
        assert any(not is_flat(flat,i) for i in range(len(sectors)))
        scale *= 2
    # Integrate the integer stress, recording each affine piece at all sites.
    start = (r+1)%len(T)
    Q = [start]
    table = {start:[0]*n}
    for f in Q:
        for a,b in sides(T[f]):
            g, = set(links[key(a,b)])-{f}
            if g == r:
                continue
            z = [table[f][j]-stress(a,b)*area(a,b,j) for j in range(n)]
            if g in table:
                assert table[g] == z
            else:
                table[g] = z
                Q.append(g)
    assert len(Q)==len(T)-1
    H = list(map(max,zip(*table.values())))
    factor = gcd(*H)
    assert factor>0 and min(H)>=0
    pts = [[x,y,1,H[i]//factor+1] for i,(x,y) in enumerate(xy)] + [[0,0,0,1]]
    return dict(flat=flat,scale=scale,vertices=pts)


def path(D, flat, constrained):
    F,T,r = (D[k] for k in ("K","T","root"))
    p = max(map(max,T))+1
    cap = D["routed" if constrained else "outer"]
    assert cap[0] == r
    if not constrained:
        return [key(p,*T[i]) for i in cap[1:]]
    nf = len(F)
    first = p-len(D["marks"])
    # Each used side of a pair has one new cell, except for a lone
    # used side. Then we choose the other diagonal and insert 2 or 3.
    insert = {}
    dual = graph(F)[0]
    used = {key(*e) for e in sides(cap)}
    for i,(x,a,_,_,b) in enumerate(D["marks"]):
        z = first+i
        seen = [(key(*dual[key(x,w)]),nf+2*i+t) for t,w in enumerate((a,b))
                if key(*dual[key(x,w)]) in used]
        assert seen
        if len(seen)==2:
            for e,j in seen:
                insert[e] = [key(p,*T[j])]
        else:
            (e,j), = seen
            row = [key(p,x,a,b),key(p,z,a,b)]
            if not is_flat(flat,i):
                row.insert(1,key(x,z,a,b))
            insert[e] = row
    out = []
    for f,g in sides(cap):
        if f != r:
            out.append(key(p,*T[f]))
        if key(f,g) in insert:
            assert r not in {f,g}
            run = insert[key(f,g)]
            if len(set(run[0]) & set(out[-1])) != 3:
                run = run[::-1]
            assert len(set(run[0]) & set(out[-1])) == 3
            assert len(set(run[-1]) & {p,*T[g]})==3
            out.extend(run)
    return out


def fixture(k):
    D = theta(k)
    models = []
    for flat in (False,True):
        model = drawing(D,flat)
        model["direct"] = path(D,flat,False)
        if D["routed"]:
            model["constrained"] = path(D,flat,True)
        print(k,"flat",flat,"scale",model["scale"],"vertices",len(model["vertices"]),
              "direct",len(model["direct"]),"constrained",len(model.get("constrained", ())))
        models.append(model)
    D["models"] = models
    return json.dumps(D, separators=(',', ':'))+'\n'


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--out",action="store_true")
    args = p.parse_args()
    for k,name in [(2,"positive"),(3,"negative")]:
        data = fixture(k)
        file = HERE/(name+".json")
        if args.out:
            file.write_text(data)
        else:
            assert data == file.read_text()
            print(name,"reproduced")
