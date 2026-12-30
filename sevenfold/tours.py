"""Extract the tree tours of a certified disk. Recover sizes from the seam data.

Inputs use the chart-free seed format. The forward pass reconstructs each
folding via walk.py, then records just the compressed tour. The reverse pass
has access to the flat sheet and this tour alone. It glues perimeter vertices,
recovers the eight corner classes, and computes their unit-edge distances.
"""
import argparse
from collections import Counter, defaultdict, deque
import json
from itertools import combinations
from pathlib import Path

import walk
from walk import require


def paper(cells):
    graph = set()
    counts = Counter()
    rim = set()
    for x, y in cells:
        q = [(x,y), (x+1,y), (x+1,y+1), (x,y+1)]
        counts.update(q)
        for a, b in zip(q,q[1:]+q[:1]):
            graph.add(tuple(sorted((a,b))))
            if (b,a) in rim:
                rim.remove((b,a))
            else:
                rim.add((a,b))
    nxt = dict(rim)
    root = min(nxt)
    require(len(rim)==len(nxt) and set(nxt)==set(nxt.values()),'boundary pinch')
    u = root
    path = []
    while u in nxt:
        path.append(u)
        u = nxt.pop(u)
    require(u==root and not nxt,'multiple loops')
    return graph, counts, path


def extract(path, frames, dims):
    # A forced vertex assignment at every paper point, including corners.
    image = {}
    for (x,y),(p,u,v) in frames.items():
        for i in (0,1):
            for j in (0,1):
                a = x+i,y+j
                b = tuple(c+i*r+j*s for c,r,s in zip(p,u,v))
                require(image.setdefault(a,b)==b,'inconsistent vertex')
    tour = [image[p] for p in path]
    n = len(tour)
    corners = {v for v in tour if all(t in (0,d) for t,d in zip(v,dims))}
    require(len(corners)==8,'missing corners')
    degree = Counter(tour)
    keep = corners | {v for v,d in degree.items() if d!=2}
    require(all(d>=2 for v,d in degree.items() if v not in corners),'flat leaf')
    require(len(keep)<=14,'too many retained vertices')
    cuts = [(i,v) for i,v in enumerate(tour) if v in keep]
    require(len(cuts)==2*len(keep)-2,'cut graph is not a tree')
    q = len(cuts)
    start = cuts[0][0]
    cuts.append((start+n,cuts[0][1]))
    neighbors = {}
    for i, ((a,x),(b,y)) in enumerate(zip(cuts,cuts[1:])):
        require((x,y) not in neighbors,'edge traversed in same direction')
        neighbors[x,y] = i
    def read(first,last):
        plan = []
        i = first
        while i<last:
            a,x = cuts[i]
            b,y = cuts[i+1]
            j = neighbors[y,x]
            require(i<j<last,'interlaced branches')
            c,d = cuts[j][0],cuts[j+1][0]
            require(d-c==b-a,'unequal passage lengths')
            require(all(tour[(a+t)%n]==tour[(d-t)%n] for t in range(b-a+1)),
                    'passages do not reverse')
            plan.append([b-a,read(i+1,j)])
            i = j+1
        return plan
    return {'start': start, 'plan': read(0,q)}


def reconstruct(flat, record):
    edges, counts, path = flat
    period = len(path)
    start = record['start']
    require(type(start) is int and 0<=start<period,'invalid start')
    def point(i):
        return path[i%period]
    def turn(i):
        return 2-counts[point(i)]
    parent = {}
    def root(v):
        while v in parent:
            v = parent[v]
        return v
    size = 0
    def parse(plan,s):
        nonlocal size
        for l,child in plan:
            size += 1
            require(type(l) is int and l>0 and size<=13,'bad edge')
            x = s+l
            y = parse(child,x)
            z = y+l
            require(z<=start+period,'past end of perimeter')
            for j in range(l+1):
                u,v = s+j,z-j
                mismatch = turn(u)+turn(v)!=0
                require(mismatch==(j==0 or j==l),'turn test failed')
                a,b = root(point(u)),root(point(v))
                if a!=b:
                    parent[a] = b
            s = z
        return s
    require(parse(record['plan'],start)==start+period,'wrong width')
    angles = Counter()
    for v,k in counts.items():
        angles[root(v)] += k
    corners = sorted(v for v,k in angles.items() if k==3)
    require(len(corners)==8 and set(angles.values())<={3,4},'bad link angles')
    graph = defaultdict(set)
    for x,y in edges:
        a,b = root(x),root(y)
        graph[a].add(b)
        graph[b].add(a)
    require(all(len(graph[v])==tot for v,tot in angles.items()),'wrong degree')
    # The shortest edge paths on the surface suffice to determine a and b.
    lengths = []
    for j,corner in enumerate(corners):
        dist = {corner:0}
        todo = deque([corner])
        while todo:
            v = todo.popleft()
            for u in graph[v]:
                if u not in dist:
                    dist[u] = dist[v]+1
                    todo.append(u)
        lengths.extend(dist[v] for v in corners[:j])
    lengths.sort()
    a,b = lengths[0],lengths[4]
    area = sum(counts.values())//4
    c,r = divmod(area//2-a*b,a+b)
    require(r==0 and c>=b and area%2==0,'impossible area')
    expected = sorted([a,b,c,a+b,a+c,b+c,a+b+c]*4)
    require(lengths==expected,'corner distances do not match')
    return [a,b,c],size


def process(doc):
    walk.check(doc)
    part, = walk.planar(doc['pieces'])
    cells = part[0]
    flat = paper(cells)
    records = []
    for dims, (seed,) in doc['targets']:
        frames = walk.propagate(part,seed,dims,set())
        rec = extract(flat[-1],frames,dims)
        shape,m = reconstruct(flat,rec)
        require(shape==sorted(dims),'wrong recovered box')
        records.append(dict(box=shape,edges=m,**rec))
    return dict(origin=flat[-1][0],perimeter=len(flat[-1]),tours=records)


def numerical_bound():
    a = [6]
    for m in range(1,14):
        n = 1+16*m*m
        a.append(12*n*n*sum(x*y for x,y in zip(a,a[::-1])))
    require(sum(a)<1306*10**96<10**100,'bound incorrect')
    return sum(a)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('seeds',type=Path)
    p.add_argument('--write',type=Path)
    args = p.parse_args()
    out = process(json.loads(args.seeds.read_text()))
    print('Perimeter',out['perimeter'],'from',out['origin'])
    for t in out['tours']:
        print(' x '.join(map(str,t['box'])), 'starts at',t['start'],
              'with',t['edges'],'edges', t['plan'])
    print('The summed exact-size bounds have',len(str(numerical_bound())),'digits.')
    if args.write:
        args.write.write_text(json.dumps(out,indent=2)+'\n')
