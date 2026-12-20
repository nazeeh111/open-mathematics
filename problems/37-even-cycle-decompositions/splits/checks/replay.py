"""Read the manuscript table and the final certificates without importing the producer."""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
assert __debug__, "run without -O"


def pair(a, b):
    assert a != b
    return min(a,b), max(a,b)


def adjacent(vertices, cyclic=True):
    assert len(set(vertices)) == len(vertices)
    if cyclic:
        assert len(vertices) >= 4 and len(vertices)%2 == 0
    return [pair(a,b) for a,b in zip(vertices,vertices[1:] + vertices[:int(cyclic)])]


def local(n,d):
    # Generate by absolute differences, deleting the matching first.
    inside = {(x,y) for x,y in combinations(range(n),2)
              if (x < 4 <= y if n == 8 else y-x in {1,3,10,12})}
    cuts = [(0,4),(1,5),(2,6),(3,7)] if n == 8 else [(0,3),(4,7),(8,11)]
    for j,(u,v) in enumerate(cuts[:d]):
        inside.remove((u,v))
        inside.update(((u,n+j),(v,n+j)))
    assert len(inside) == 2*n+d
    return inside


def printed():
    article = HERE.parent
    if article.parent.name == "anc":
        article = article.parent.parent
    s = (article/"examples.tex").read_text()
    pattern = r"(8|13)&([01]{3})&" + r"&\s*".join([r"\s*\\mathtt\{([0-9a-cA-C,]+)\}"]*4)
    rows = re.findall(pattern,s)
    assert [(int(r[0]),r[1]) for r in rows] == [(8,"100"),(8,"111"),
        (13,"100"),(13,"010"),(13,"001"),(13,"111")]
    for length,bits,*words in rows:
        n = int(length)
        obtained = []
        def walk(w):
            p = ["0123456789ABC".index(c) if c not in "abc" else n+"abc".index(c)
                 for c in w]
            assert all(0 <= x < n+3 for x in p)
            return p
        for i,word in enumerate(words[:3]):
            v = walk(word)
            assert {v[0]-n,v[-1]-n} == {0,1,2}-{i}
            assert all(x<n for x in v[1:-1]) and (len(v)-1)%2 == int(bits[i])
            obtained.extend(adjacent(v,False))
        for word in words[3].split(","):
            v = walk(word)
            assert max(v)<n
            obtained.extend(adjacent(v))
        assert Counter(obtained) == Counter(local(n,3))
    print("Manuscript rows",len(rows))


def model(name):
    if name == "ring8":
        # step-one slots 0,2 and step-two slots 1,3
        n = 80
        groups = [list(range(8*i,8*i+8)) for i in range(8)]
        links = [[64+2*i,65+2*i,64+(2*i-2)%16,64+(2*i-3)%16] for i in range(8)]
    else:
        assert name == "petersen"
        n = 100
        groups = [list(range(13))]+[list(range(13+8*i,21+8*i)) for i in range(9)]
        links = [sorted([85+i,85+(i-1)%5,95+i]) for i in range(5)]
        links += [sorted([90+i,90+(i-2)%5,95+i]) for i in range(5)]

    E = set()
    ends = {}
    for i,(g,m) in enumerate(zip(groups,links)):
        labels = g+m
        for t in m:
            ends.setdefault(t,[]).append(i)
        for u,v in local(len(g),len(m)):
            e = pair(labels[u],labels[v])
            assert e not in E
            E.add(e)
    assert all(len(e)==2 for e in ends.values()) and len(E) == 2*n
    return n,E,groups,links,ends


def masks(n,E):
    a = [0]*n
    for u,v in E:
        assert 0 <= u < v < n
        a[u] |= 1<<v
        a[v] |= 1<<u
    return a


def reach(a, left):
    done, q = 0, left & -left
    while q:
        e = q & -q
        done |= e
        q = (q | (left & a[e.bit_length()-1])) & ~done
    return done


def cuts(a):
    n = len(a)
    allbits = (1<<n)-1
    triples, shores, checked = [],set(),0
    for k in range(4):
        for seq in combinations(range(n),k):
            checked += 1
            rest = allbits ^ sum(1<<i for i in seq)
            part = reach(a,rest)
            if part == rest:
                continue
            assert k==3
            triples.append(seq)
            other = rest ^ part
            assert reach(a,other)==other
            for q in (part,other):
                if 4 <= q.bit_count() <= n-4 and all((a[i]&q).bit_count()==2 for i in seq):
                    shores.add(q)
    return checked, triples, shores


def capacitated(a,first,second):
    # Available arcs of the originally bidirected unit network.
    # Each unordered edge has a residual multiplicity in {0,1,2}
    # in either direction. Arcs out of the target pair and arcs into
    # the source pair are never used in an augmenting path.
    n = len(a)
    pos = a.copy()
    double = [0]*n
    for _ in range(6):
        pred = [-1]*n
        q = deque(first)
        for s in first:
            pred[s] = s
        v = None
        while q:
            u = q.popleft()
            if u in second:
                v = u
                break
            b = pos[u]
            while b:
                low = b & -b
                b ^= low
                j = low.bit_length()-1
                if pred[j]<0:
                    pred[j] = u
                    q.append(j)
        assert v is not None, (first,second,"cut below six")
        while v not in first:
            u = pred[v]
            if double[u] >> v & 1:
                double[u] ^= 1<<v
                assert not pos[v] >> u & 1
                pos[v] |= 1<<u
            else:
                assert (pos[u] >> v & 1) and (pos[v] >> u & 1)
                pos[u] ^= 1<<v
                double[v] |= 1<<u
            v = u


def atom(a,E):
    count = 0
    for first in sorted(E)[:5]:
        for second in sorted(E):
            if set(first).isdisjoint(second):
                capacitated(a,first,second)
                count += 1
    return count


def bipartite(n,edges):
    a = masks(n,edges)
    assert all(b.bit_count()%2==0 for b in a)
    tone = {}
    for r in range(n):
        if r in tone:
            continue
        tone[r] = 0
        q = [r]
        while q:
            x = q.pop()
            b = a[x]
            while b:
                t = b & -b
                b ^= t
                y = t.bit_length()-1
                if y not in tone:
                    q.append(y)
                    tone[y] = 1-tone[x]
                assert tone[x] != tone[y]


def check_witness(w,name):
    assert w["example"]==name
    n,E,groups,links,ends = model(name)
    assert w["order"] == n
    if name == "ring8":
        assert len(w["layers"]) == 2
        C = []
        for layer in w["layers"]:
            bipartite(n,[e for c in layer for e in adjacent(c)])
            C.extend(layer)
    else:
        C = w["cycles"]
        cover = w["cover"]
        assert len(cover) == 6
        edges = Counter()
        allturns = set()
        assert len(w["turns"])==10 and all(b in (1,2,4,7) for b in w["turns"])
        for face,cyc in zip(cover,C[-6:]):
            assert len(face)==len(set(face))==5
            outer = [i for i in cyc if i in ends]
            assert len(outer)==5
            q = 0
            for k,v in enumerate(face):
                line = pair(v,face[k-1])
                edges[line] += 1
                assert line==tuple(ends[outer[k]])
                skip, = set(links[v])-{outer[k],outer[(k+1)%5]}
                j = links[v].index(skip)
                allturns.add((v,j))
                m = cyc.index(outer[k])
                z = cyc.index(outer[(k+1)%5])
                path = cyc[m:z] if z > m else cyc[m:]+cyc[:z]
                assert set(path[1:]).issubset(groups[v])
                bit = w["turns"][v] >> j & 1
                assert len(path)%2 == bit
                q ^= bit
            assert q==0
        assert edges == Counter({tuple(s):2 for s in ends.values()})
        assert len(allturns)==30
        assert not any(c in ends for y in C[:-6] for c in y)
    assert all(type(v) is int for y in C for v in y)
    assert Counter(e for y in C for e in adjacent(y)) == Counter(E)
    return len(C)


def main(folder):
    printed()
    for name in ("ring8","petersen"):
        w = json.loads((folder/(name+".json")).read_text())
        count = check_witness(w,name)
        cycle = w["cycles"][0] if name=="petersen" else w["layers"][0][0]
        cycle[1] = cycle[0]
        try:
            check_witness(w,name)
        except AssertionError:
            pass
        else:
            raise ValueError("accepted a repeated vertex")
        n,E,groups,links,ends = model(name)
        a = masks(n,E)
        assert all(k.bit_count()==4 for k in a)
        assert not any(a[u]&a[v] for u,v in E)
        tests = atom(a,E)
        nd,triples,shores = cuts(a)
        p = 0
        if name=="petersen":
            sets = [sum(1<<j for j in g) for g in groups]
            assert set(triples)==set(map(tuple,links))
            assert len(shores)==20 and set(sets).issubset(shores)
            assert all(any(x & y == y for y in sets) for x in shores)
            p = len(sets)
        else:
            assert not triples and not shores
        print(name,n,len(E),"cycles",count,"deletions",nd,"flows",tests,
              "triples",len(triples),"shores",len(shores),"packing",p,flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"witness")
