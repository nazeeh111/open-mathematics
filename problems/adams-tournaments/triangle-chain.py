"""Boundary certificates for one directed triangle and one transitive triple."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

pair = run_path(str(Path(__file__).with_name("triangle-pair.py")))
inside = set(pair["internal"]) - {(5,3)} | {(3,5)}


def rotate(mask, shift):
    return sum((mask >> (3*i+j) & 1) << (3*((i+shift)%3)+j)
               for i in range(3) for j in range(3))


def certificate(edges):
    before = pair["totals"](edges)
    changes = {}
    for edge in sorted(edges,key=lambda e:(e not in inside,e)):
        after = pair["totals"](edges - {edge} | {edge[::-1]})
        after.subtract(before)
        changes[edge] = after
        if after[()] < 0 and max(after.values()) <= 0:
            return [edge]
    for first,second in combinations(changes,2):
        a,b = changes[first],changes[second]
        for k in range(1,5):
            for h in range(1,5):
                if k*a[()]+h*b[()] < 0 and all(k*a[t]+h*b[t]<=0 for t in before.keys()|a.keys()|b.keys()):
                    return [first]*k+[second]*h
    return []


if __name__ == "__main__":
    counts = Counter()
    for mask in range(512):
        orbit = {rotate(mask,s) for s in range(3)}
        if mask != min(orbit):
            continue
        edges = pair["core"](mask) - {(5,3)} | {(3,5)}
        def has_path(a,b):
            return any((a,z) in edges and (z,b) in edges for z in range(6))
        if any(has_path(v,u) and not has_path(u,v) for u,v in inside):
            counts["shortcut-free"] += len(orbit)
            continue
        proof = certificate(edges)
        print(mask,proof,flush=True)
        counts["boundary certificate" if proof else "outstanding"] += len(orbit)
    print(dict(sorted(counts.items())))
    assert counts == {"shortcut-free":476, "boundary certificate":30, "outstanding":6}
    for mask, weights in [(84,(1,3)),(245,(3,1))]:
        edges = pair["core"](mask) - {(5,3)} | {(3,5)}
        after = pair["totals"](edges - {(3,4)} | {(4,3)})
        after.subtract(pair["totals"](edges))
        assert {t:k for t,k in after.items() if k} == {
            ():-1, ((0,1),):-weights[0], ((1,0),):-weights[1],
            ((0,0),(1,1)):-8, ((0,1),(1,0)):8}
