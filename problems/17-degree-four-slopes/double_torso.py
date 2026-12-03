"""Exact small controls for absorption of the sole double edge."""
from itertools import combinations


def cut(edges, region):
    return sum((a in region) != (b in region) for a,b in edges)


def check_torso(edges):
    vertices = sorted({v for edge in edges for v in edge})
    assert all(sum(v in edge for edge in edges)==4 for v in vertices)
    assert all(cut(edges,set(part))>=4 for size in range(1,len(vertices))
               for part in combinations(vertices,size))


def split(edges, x):
    neighbors = sorted(b if a==x else a for a,b in edges if x in (a,b))
    assert len(neighbors)==4
    # Separate the two occurrences of a repeated neighbor, when present.
    if len(set(neighbors))==3:
        w = next(v for v in neighbors if neighbors.count(v)==2)
        a,b = [v for v in neighbors if v!=w]
        neighbors = [w,a,w,b]
    y = 1+max(max(edge) for edge in edges)
    result = [edge for edge in edges if x not in edge] + [(x,y)]*2
    result += [tuple(sorted((x,v))) for v in neighbors[:2]]
    result += [tuple(sorted((y,v))) for v in neighbors[2:]]
    return result


def absorb(edges):
    repeated = [e for e in set(edges) if edges.count(e)>1]
    assert len(repeated)==1 and edges.count(repeated[0])==2
    region = set(repeated[0])
    vertices = {v for e in edges for v in e}
    while region!=vertices:
        assert cut(edges,region)==4
        outside = [b if a in region else a for a,b in edges if (a in region)!=(b in region)]
        w = next((v for v in outside if outside.count(v)>=2),None)
        if w is None:
            merged = [(min(region) if a in region else a,min(region) if b in region else b)
                      for a,b in edges if not (a in region and b in region)]
            assert len({tuple(sorted(e)) for e in merged})==len(merged)
            check_torso(merged)
            break
        region.add(w)
    return len(region)


if __name__=='__main__':
    edges = list(combinations(range(5),2))
    for i in range(1,7):
        edges = split(edges,0)
        check_torso(edges)
        assert absorb(edges)==i+1
    print('Six single-double torsos passed all cuts and absorbed regions of sizes 2 through 7.')
