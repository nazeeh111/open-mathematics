#!/usr/bin/env python3
"""Positive witnesses for the two-tree construction. No graph exclusion by search."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CASES = [(8, 3, "pentagons", "unit"), (12, 5, "mixed", "unit"),
         (16, 3, "sevens", "unit"), (32, 3, "sevens", "signed")]


def pair(a, b):
    return (a, b) if a < b else (b, a)


def bit(a):
    return 1 << a


def mask(E):
    m = 0
    for e in E:
        m ^= bit(e)
    return m


def reduce_basis(rows):
    """Tag each row of a triangular basis by the generator combination."""
    pivots = {}
    for i, a in enumerate(rows):
        z = bit(i)
        while a:
            p = a.bit_length()-1
            if p not in pivots:
                pivots[p] = a,z
                break
            r,b = pivots[p]
            z ^= b
            a ^= r
    return pivots


def expand(basis, a):
    z = 0
    while a:
        b,c = basis[a.bit_length()-1]
        a ^= b
        z ^= c
    return z


def solve(rows, target):
    basis = reduce_basis(rows)
    s = 0
    for j,(r,c) in sorted(basis.items()):
        if ((target & c).bit_count() ^ (r & s).bit_count()) & 1:
            s |= bit(j)
    assert mask(i for i,row in enumerate(rows) if (s & row).bit_count() % 2) == target
    return s


def generators(s):
    """Pairs of a local kernel's edge support and its independent sites."""
    if s == 5:
        from itertools import combinations
        for points in combinations(range(s),3):
            yield set(combinations(points,2)), sorted(set(range(s))-set(points))
    else:
        for j in range(s):
            a,b,c = j,(j+2)%7,(j+4)%7
            tri = {pair(a,b),pair(b,c),pair(c,a)}
            yield tri, [(j+k)%7 for k in (3,5,6)]
        yield {(0,3),(0,4),(1,3),(1,4)},[2,5,6]


def build(c,r,mode,weight):
    size = [5 if mode=="pentagons" or (mode=="mixed" and i%3) else 7 for i in range(c)]
    offset = [sum(size[:i]) for i in range(c+1)]
    links = [(k*j%c,k*(j+1)%c) for k in (1,r) for j in range(c)]
    links += [(i,i+c//2) for i in range(c//2)]
    t = list(range(c-1))
    u = list(range(c,2*c-1))
    surplus = [i for i in range(len(links)) if i not in t+u]
    owner = {}
    def insert(e,seen):
        for j in links[e]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or insert(owner[j],seen):
                owner[j] = e
                return True
        return False
    for e in surplus:
        assert insert(e,set())
    pivot = [next(x for x in owner if owner[x] == e) for e in surplus]
    contacts = []
    copies = []
    edges = []
    for i,s in enumerate(size):
        inc = [e for e,ends in enumerate(links) if i in ends]
        assert len(inc)==5
        step = 1 if s==5 else 2
        marked = {inc[(i+2*j)%5]:pair(j,(j+step)%s) for j in range(5)}
        contacts.append(marked)
        parts = {}
        for a in range(s):
            for b in range(a+1,s):
                if s==7 and b-a in (1,6):
                    continue
                x,y = offset[i]+a,offset[i]+b
                if (a,b) in marked.values():
                    h = next(e for e in inc if marked[e]==(a,b))
                    parts[a,b] = (pair(x,offset[-1]+h),pair(y,offset[-1]+h))
                else:
                    parts[a,b] = (pair(x,y),)
                edges.extend(parts[a,b])
        copies.append(parts)
    edges.sort()
    idx = {e:i for i,e in enumerate(edges)}
    h = (1 << len(edges))-1
    if weight == "signed":
        h = mask(k for k in range(len(edges)) if (k*k+11*k+31)%43 < 19)
        if h.bit_count()%2:
            h ^= 1
    local = []
    for part in copies:
        local.append({a:sum((h>>idx[e])&1 for e in es)%2 for a,es in part.items()})
    tot = [sum(d.values())%2 for d in local]
    # U is a path. Set the sole incoming bit at each leaf to its prescribed oddness.
    adjust = set()
    for e in u:
        i,j = links[e]
        if tot[i]:
            adjust.add(e)
            tot[j] ^= 1
            tot[i] ^= 1
    assert not any(tot)
    # Coordinates of the fundamental cycles on the links of D.
    position = {k*r%c:k for k in range(c)}
    cycles = []
    for e in surplus:
        a,b = sorted(position[x] for x in links[e])
        cycles.append(set(u[a:b]) | {e})

    def vector(i,supp):
        return mask(j for j,z in enumerate(cycles)
                    if sum(e in z and xy in supp for e,xy in contacts[i].items()) % 2)

    def test(i,supp):
        return (sum(local[i][a] for a in supp)
                +sum(e in adjust and xy in supp for e,xy in contacts[i].items()))%2

    chosen = {}
    cols = list(map(bit, range(len(pivot))))
    for j,i in enumerate(pivot):
        for supp,sites in generators(size[i]):
            cols[j] = vector(i,supp)
            if len(reduce_basis(cols))==len(pivot):
                chosen[i] = supp,sites
                break
        assert i in chosen
    sol = solve(cols,mask(j for j,i in enumerate(pivot) if test(i,chosen[i][0])))
    for j,z in enumerate(cycles):
        if sol & bit(j):
            adjust ^= z
    for i,s in enumerate(size):
        if i not in chosen:
            chosen[i] = next((a,b) for a,b in generators(s) if not test(i,a))
        assert test(i,chosen[i][0])==0
        assert (sum(local[i].values())+sum(e in adjust for e in contacts[i]))%2 == 0

    I = sorted([offset[i]+v for i,(a,sites) in chosen.items() for v in sites]
               +[offset[-1]+e for e in u+surplus])
    n = offset[-1]+len(links)
    slots = [[] for _ in range(n)]
    for k,(v,w) in enumerate(edges):
        slots[v].append(k)
        slots[w].append(k)
    rows = [mask(slot) for slot in slots]
    for i in I:
        a,b,d,_ = slots[i]
        rows.extend([bit(a)^bit(b),bit(a)^bit(d)])
    basis = reduce_basis(rows)
    assert len(basis)==n-1+2*len(I)
    coeff = expand(basis,h)>>n
    target = mask(n+(j^1) for j in range(2*len(I)) if coeff & bit(j))
    layer = solve(rows,target)
    out = []
    for bitval in (0,1):
        graph = [set() for _ in range(n)]
        for k,(v,w) in enumerate(edges):
            if (layer>>k)&1==bitval:
                graph[v].add(w)
                graph[w].add(v)
        while any(graph):
            v = next(i for i in range(n) if graph[i])
            walk = []
            while v not in walk:
                walk.append(v)
                w = min(z for z in graph[v] if len(walk)==1 or z!=walk[-2])
                v = w
            seq = walk[walk.index(v):]
            for x,y in zip(seq,seq[1:]+seq[:1]):
                graph[x].remove(y)
                graph[y].remove(x)
            assert not sum((h>>idx[pair(x,y)])&1 for x,y in zip(seq,seq[1:]+seq[:1]))%2
            out.append(seq)
    return dict(edges=edges, weights=hex(h), sites=I, pivots=pivot, adjustment=sorted(adjust),
                columns=cols, chosen=[chosen[i][1] for i in range(c)], layer=hex(layer),
                cycles=out)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    args=parser.parse_args()
    args.folder.mkdir(parents=True,exist_ok=True)
    tag=sha256(Path(__file__).read_bytes()).hexdigest()
    for case in CASES:
        dest=args.folder/f"network-{case[0]}.json"
        if dest.is_file():
            rec=json.loads(dest.read_text())
            if rec.get("tag")!=tag or rec.get("case")!=list(case):
                raise RuntimeError(f"stale file {dest}, choose a new folder")
            print("already built",dest)
            continue
        rec=dict(tag=tag,case=case,**build(*case))
        tmp=dest.with_suffix(".tmp")
        tmp.write_text(json.dumps(rec,separators=(",",":"))+"\n")
        tmp.replace(dest)
        print(dest,len(rec["edges"])//2,len(rec["cycles"]),flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    main()
