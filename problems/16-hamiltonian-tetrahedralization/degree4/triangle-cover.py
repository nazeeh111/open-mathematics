"""Construct and check spanning path covers on simplicial chain-patch fixtures."""
from collections import defaultdict, Counter
from itertools import combinations, pairwise

def triangle(*v):
    return frozenset(v)

def edge(u,v):
    return tuple(sorted((u,v)))

def ladder(q, k, label, apex):
    # q has cyclic order pole, end, pole, end.
    u,a,v,b = q
    rim = [a]+list(range(label,label+k))+[b]
    top = [triangle(u,i,j) for i,j in pairwise(rim)]
    bot = [triangle(v,i,j) for i,j in pairwise(rim)]
    tl,bl,tr,br = edge(u,a),edge(v,a),edge(u,b),edge(v,b)
    if apex==u:
        return [[(bl,br,bot)]]
    if apex==v:
        return [[(tl,tr,top)]]
    if apex==a:
        return [[(tr,br,top[:0:-1]+bot[1:])]]
    if apex==b:
        return [[(tl,bl,top[:-1]+bot[-2::-1])]]
    return [[(tl,tr,top),(bl,br,bot)],
            [(tl,bl,top[:1]+bot[:1]),(tr,br,top[:0:-1]+bot[1:])]]

def triangle_options(f,apex):
    if apex in f:
        return []
    p = [edge(a,b) for a,b in combinations(f,2)]
    return [[(p[i],p[(i+1)%3],[triangle(*f)]),(p[(i+2)%3],None,[])]
            for i in range(3)]

def strands(options, indices):
    segments = [r for patterns,i in zip(options,indices) for r in patterns[i]]
    ends = defaultdict(list)
    for j,(a,b,cells) in enumerate(segments):
        for k,p in enumerate((a,b)):
            if p is not None:
                ends[p].append((j,k))
    mate = {}
    for group in ends.values():
        assert len(group)<=2
        if len(group)==2:
            a,b=group
            mate[a]=b
            mate[b]=a
    opened,closed = [],[]
    visited=set()
    all_ports=[(j,k) for j in range(len(segments)) for k in (0,1)]
    for start in sorted(all_ports,key=lambda p:p in mate):
        if start[0] in visited:
            continue
        j,k=start
        path=[]
        while j not in visited:
            visited.add(j)
            cells=segments[j][2]
            path.extend(cells[::-1] if k else cells)
            following=mate.get((j,1-k))
            if following is None:
                opened.append(path)
                break
            j,k=following
        else:
            assert (j,k)==start
            closed.append(path)
    return opened,closed

def construct(tris,quads,apex):
    options=[]
    facets=set(map(frozenset,tris))
    label=1+max(v for q,_ in quads for v in q)
    for q,k in quads:
        initial=ladder(q,k,label,None)
        for _,_,cells in initial[0]:
            facets.update(cells)
        options.append(ladder(q,k,label,apex))
        label+=k
    options.extend(p for f in tris if (p:=triangle_options(f,apex)))
    degrees=Counter(v for f in facets for v in f)
    sides={e for f in facets for e in combinations(sorted(f),2)}
    graph_triangles={frozenset((a,b,c)) for a,b,c in combinations(degrees,3)
                     if {edge(a,b),edge(b,c),edge(a,c)}<=sides}
    assert graph_triangles==facets and all(d>=4 for d in degrees.values())
    assert set(map(frozenset,tris))=={f for f in facets if all(degrees[v]!=4 for v in f)}
    indices=[0]*len(options)
    opened,closed=strands(options,indices)
    while len(closed) > (0 if tris else 1):
        count=len(closed)
        for i,patterns in enumerate(options):
            previous=indices[i]
            for choice in range(len(patterns)):
                indices[i]=choice
                opened,closed=strands(options,indices)
                if len(closed)<count:
                    break
            else:
                indices[i]=previous
                continue
            break
        else:
            raise AssertionError('a circuit could not be merged')
    assert len(opened)==len(tris)//2
    paths=[path for path in opened+closed if path]
    covered=[f for path in paths for f in path]
    assert len(covered)==len(set(covered))
    assert set(covered)=={f for f in facets if apex not in f}
    assert all(len(a&b)==2 for path in paths for a,b in pairwise(path))
    if closed:
        assert len(closed)==1 and len(closed[0][0]&closed[0][-1])==2
    return len(paths)

def run():
    prism=[((i,(i+1)%3,(i+1)%3+3,i+3),1+i) for i in range(3)]
    cube=[(0,1,2,3),(4,5,6,7),(0,4,5,1),(1,5,6,2),(2,6,7,3),(3,7,4,0)]
    fixtures=[('disjoint triangles',[(0,1,2),(3,4,5)],prism)]
    for count in (0,1,2):
        fs=[t for a,b,c,d in cube[:count] for t in ((a,b,c),(a,c,d))]
        fixtures.append((f'{count} split cube faces',fs,[(q,1+j%3) for j,q in enumerate(cube[count:])]))
    for name,tri,quad in fixtures:
        high=sorted({v for q,k in quad for v in q})
        result=[construct(tri,quad,w) for w in [None]+high]
        print(name,len(result),'boundary and apex checks; max paths',max(result))

if __name__=='__main__':
    run()
