"""Exact common-subspace extension audit for Steane ternary stabilizer pairs."""

from collections import Counter
from itertools import product
import sys
from pathlib import Path

from seed_catalogue import EDGES, FANO, SITES, TRIPLES, complement_normal, dot, matrix


def rref(rows, width=14):
    span = [list(row) for row in rows]
    pivots = []
    for k in range(width):
        pivot = next((i for i in range(len(pivots), len(span)) if span[i][k]), None)
        if pivot is None:
            continue
        start = len(pivots)
        span[start], span[pivot] = span[pivot], span[start]
        span[start] = [(span[start][k]*x)%3 for x in span[start]]
        for i, row in enumerate(span):
            if i != start and row[k]:
                span[i] = [(x-row[k]*y)%3 for x,y in zip(row,span[start])]
        pivots.append(k)
    return span[:len(pivots)], pivots


def symplectic_nullspace(rows):
    # A constraint on (x,z) from (u,v) is x.v-z.u=0.
    matrix, pivots = rref([tuple(w[7:])+tuple((-x)%3 for x in w[:7]) for w in rows])
    kernel = []
    for k in range(14):
        if k in pivots:
            continue
        v = [int(i==k) for i in range(14)]
        for i,j in enumerate(pivots):
            v[j] = (-matrix[i][k])%3
        kernel.append(v)
    return kernel


def extend_span(shared):
    common, _ = rref(shared)
    quotient_basis = []
    span = common[:]
    for v in symplectic_nullspace(common):
        trial, _ = rref(span+[v])
        if len(trial)>len(span):
            quotient_basis.append(v)
            span = trial
    assert len(quotient_basis) == 2*(7-len(common))
    return common, quotient_basis


def bad_triples(lagrangian):
    result = []
    for triple in TRIPLES:
        columns = tuple(j for j in range(14) if j%7 not in triple)
        projected = [[row[j] for j in columns] for row in lagrangian]
        if len(rref(projected,width=8)[0])<7:
            result.append(triple)
    return result


def audit(graph):
    normals = [complement_normal(graph, line) for line in FANO]
    shared = [v+[dot(row,v) for row in graph] for v in normals]
    common, quotient = extend_span(shared)
    graph_basis = [[int(i==j) for j in SITES]+graph[i] for i in SITES]
    assert not bad_triples(graph_basis)
    graph_rref = rref(graph_basis)[0]
    if not quotient:
        assert common==graph_rref
        return 7, (0,), 1
    assert len(quotient)==2
    extensions = []
    for a,b in ((1,0),(0,1),(1,1),(1,2)):
        candidate = [(a*x+b*y)%3 for x,y in zip(*quotient)]
        extension,_ = rref(common+[candidate])
        extensions.append(extension)
    assert len({tuple(map(tuple,L)) for L in extensions}) == 4
    assert graph_rref in extensions
    profile = tuple(sorted(len(bad_triples(L)) for L in extensions))
    return 6, profile, profile.count(0)


def load():
    path = Path(__file__).with_name("seed_inputs.txt")
    for row in path.read_text().splitlines():
        if row.startswith("#"):
            continue
        cls,placement,str_edges,rank,*_ = row.split()
        graph = matrix([(i,j,int(weight)) for (i,j),weight in zip(EDGES,str_edges)])
        yield int(cls),int(placement),int(rank),graph


def extension_inputs():
    for cls,place,rank,g in load():
        if rank==7:
            continue
        normals=[complement_normal(g,l) for l in FANO]
        reduced,pivots=rref(normals,7)
        free=next(i for i in SITES if i not in pivots)
        h=[int(i==free) for i in SITES]
        for row,i in zip(reduced,pivots):
            h[i]=(-row[free])%3
        pivot=next(i for i in SITES if h[i])
        h=[x*h[pivot]%3 for x in h]
        other=cls+1
        G=[[(g[i][j]+other*h[i]*h[j])%3 for j in SITES] for i in SITES]
        assert not bad_triples([[int(i==j) for j in SITES]+G[i] for i in SITES])
        valid=[sum(c[i]*3**i for i in SITES) for c in product(range(3),repeat=7)
               if not c[pivot] and all(dot(c,n) for n in normals)]
        print(cls,place,other,*h,*(g[i][j] for i in SITES for j in SITES),len(valid),*valid)


if __name__ == "__main__":
    if sys.argv[1:] == ["--extension-inputs"]:
        extension_inputs()
        sys.exit()
    result = Counter()
    for cls, placement, expected_rank, graph in load():
        rank, profile, viable = audit(graph)
        assert rank==expected_rank
        result[cls,rank,profile,viable] += 1
    assert result == {(cls,6,(0,0,2,6),2):14 for cls in (0,1)} | {
        (cls,7,(0,),1):16 for cls in (0,1)
    }
    for label,count in sorted(result.items()):
        print(*label,count)
