"""Lift cycle double covers on the Petersen graph to signed partitions."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
from hashlib import sha256
import argparse
import json

from pieces import build_piece, cycle_edges, edge, petersen, solve, bits


def contacts(v):
    u, step = (0,1) if v<5 else (5,2)
    return [edge(v,z) for z in ((v+5)%10, u+(v+step)%5, u+(v-step)%5)]


def choices(mode, v):
    m = 3 if mode in ("unit", "single") else 3+v%3
    size = 4*m+1
    if mode == "unit":
        return m, (1<<(2*size+3))-1
    if mode == "bypass":
        return m, (1 << (v%size)) ^ (1 << (size + 4)) ^ (1 << (size + 10))
    if mode == "single":
        return m, (1 << (size+4)) ^ (1 << (size+10)) if v==0 else 0
    if mode == "mixed":
        if v in (2,4,6,9):
            return m, 0
        if v in (3,8):
            return m, (1 << (size+4)) ^ (1 << (size+10))
        return m, (1<<(2*size+3))-1
    raise ValueError(mode)


def pick_network(required, keep):
    links = petersen()
    # Undirected cycles, starting at their minimum label with one orientation.
    cycles = []
    def extend(W):
        for x in range(W[0],10):
            if edge(W[-1],x) not in links:
                continue
            if x not in W:
                extend(W+[x])
            elif x==W[0] and len(W)>2 and W[1]<W[-1]:
                cycles.append((W,set(cycle_edges(W))))
    for v in range(10):
        extend([v])
    for k in range(max(3,len(required)),16):
        for Y in combinations(links,k):
            H = set(Y)
            if not keep <= H:
                continue
            degree = Counter(x for e in Y for x in e)
            if not required<=set(degree) or 1 in degree.values():
                continue
            seen = set(Y[0])
            for _ in range(10):
                for e in Y:
                    if seen.intersection(e):
                        seen.update(e)
            if set(degree)!=seen:
                continue
            pivots = {v for v in required if degree[v]==2}
            have = [(W,E) for W,E in cycles if E<=H]
            if any(not pivots.intersection(W) for W,E in have):
                continue
            if set().union(*(E for W,E in have))!=H:
                continue
            def cover(R):
                if not any(R.values()):
                    return []
                e = next(f for f in Y if R[f])
                for W,E in have:
                    if e in E and all(R[f] for f in E):
                        S = R.copy()
                        S.subtract(E)
                        z = cover(S)
                        if z is not None:
                            return [W]+z
                return None
            solution = cover(Counter(Y+Y))
            if solution is not None:
                return H,solution
    raise ValueError("no active network")


def make(mode):
    M = petersen()
    P = {}
    nodes = []
    next_id = 15
    for v in range(10):
        m,w = choices(mode,v)
        E,signs,total,tri,B,closed = build_piece(m,w)
        n = 4*m+1
        ids = list(range(next_id,next_id+n)) + [M.index(e) for e in contacts(v)]
        next_id += n
        nodes.append(dict(m=m, signs=hex(signs)))
        P[v] = dict(ids=ids,n=n,E=E,weights={edge(*E[j]) for j in bits(w)},
                    total=total,tri=tri,B=B,closed=closed)
    required = {v for v in P if P[v]["closed"] is None}
    marks = {v:contacts(v)[i] for v in required for i in range(3)
             if P[v]["total"] and len(P[v]["B"][i])==1}
    if mode == "unit":
        # The two displayed kernel tests guarantee full sets at the other incidences.
        assert all(e==contacts(v)[0] for v,e in marks.items())
        marks = {v:contacts(v)[0] for v in required}
    keep = {(v,w) for v,w in M if marks.get(v)==marks.get(w)==(v,w)}
    H,cover = pick_network(required,keep)
    paths, local = {}, {}
    choices2 = {}
    initial, turns = 0, {}
    for v,A in P.items():
        n,edges = A["n"], contacts(v)
        turns[v] = {}
        for ix,C in enumerate(cover):
            if v in C:
                j = C.index(v)
                pair = (C[j-1],C[(j+1)%len(C)])
                turns[v][ix] = tuple(n+edges.index(edge(v,z)) for z in pair)
        if not turns[v]:
            local[v] = A["closed"]
        elif len(turns[v])==3:
            T,local[v] = A["tri"]
            for ix,(x,y) in turns[v].items():
                W = next(R for R in T if {x,y}=={R[0],R[-1]})
                paths[v,ix] = W if W[0]==x else W[::-1]
        else:
            i = next(j for j,e in enumerate(edges) if e not in H)
            key = edges[i]
            opts = []
            for Q,L in A["B"][i].values():
                for a,b in (Q,Q[::-1]):
                    d = {}
                    for ix,W in zip(turns[v],(a,b)):
                        x,y = turns[v][ix]
                        d[v,ix] = W if W[0]==x else W[::-1]
                        assert (d[v,ix][0],d[v,ix][-1])==(x,y)
                    at = {j for (u,j),W in d.items() if n+i in W}
                    opts.append((d,L,at))
            choices2.setdefault(key,[]).append((v,opts))
            D,L,_ = opts[0]
            paths.update(D)
            local[v] = L
    def parity(v,W):
        return sum(edge(a,b) in P[v]["weights"] for a,b in zip(W,W[1:]))%2
    for (v,j),W in paths.items():
        initial ^= parity(v,W)<<j
    allow = sorted(v for v in required if len(turns[v])==2)
    t = solve([sum(1<<ix for ix in turns[v]) for v in allow],initial)
    if t is None:
        raise ValueError("inconsistent index parities")
    toggle = {allow[i] for i in bits(t)}
    for Y in choices2.values():
        pool = []
        for v,opts in Y:
            j = next(iter(turns[v]))
            wanted = parity(v,paths[v,j]) ^ (v in toggle)
            pool.append([(D,L,Z) for D,L,Z in opts if parity(v,D[v,j])==wanted])
        for selected in product(*pool):
            if len(selected)==1 or not selected[0][2].intersection(selected[1][2]):
                for (v,_),(D,L,Z) in zip(Y,selected):
                    local[v] = L
                    paths.update(D)
                break
        else:
            raise ValueError("contact used twice")
    cycles = []
    for j,C in enumerate(cover):
        W = []
        for v in C:
            W.extend(P[v]["ids"][x] for x in paths[v,j][:-1])
        cycles.append(W)
    for v,L in local.items():
        for R in L:
            cycles.append([P[v]["ids"][x] for x in R])
    return dict(mode=mode,nodes=nodes,cover=cover,cycles=cycles)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("folder",type=Path)
    folder = parser.parse_args().folder
    folder.mkdir(exist_ok=True,parents=True)
    tag = sha256(b"".join(Path(__file__).with_name(f).read_bytes()
                         for f in ("pieces.py","construct.py"))).hexdigest()
    for mode in ("unit","mixed","single","bypass"):
        dest = folder/(mode+".json")
        if dest.exists():
            old = json.loads(dest.read_bytes())
            if old["producer"]!=tag or old["mode"]!=mode:
                raise ValueError(f"existing file differs in {folder}, use a new folder")
            print(mode,"checkpoint",flush=True)
            continue
        obj = make(mode)
        obj["producer"] = tag
        temp = dest.with_suffix(".tmp")
        temp.write_text(json.dumps(obj,separators=(",",":"),sort_keys=True)+"\n")
        temp.replace(dest)
        print(mode,len(obj["cover"]),len(obj["cycles"]),flush=True)


if __name__ == "__main__":
    main()
