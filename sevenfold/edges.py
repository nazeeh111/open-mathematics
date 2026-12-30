"""Check the uncompressed edge lists used in the Lean counting theorem.

A leaf is chosen as time zero separately in each folding. Every list is
derived from the physical images of paper vertices. This script does not
need a layout of the seam tree or any modular folding data.
"""
from collections import Counter
import argparse
from itertools import product
import json
from pathlib import Path

from walk import require, planar, propagate, check
from tours import paper


def spatial_arrows(bound):
    """Enumerate the two directions of every surface grid edge.

    A unit step along one axis lies on the boundary exactly if either
    transverse coordinate is an endpoint of its interval.
    """
    for axis in range(3):
        j,k = (axis+1)%3,(axis+2)%3
        for s,t in product(range(bound[j]+1),range(bound[k]+1)):
            if s not in (0,bound[j]) and t not in (0,bound[k]):
                continue
            p = [0,0,0]
            p[j],p[k] = s,t
            for i in range(bound[axis]):
                a = tuple(p)
                p[axis] = i+1
                b = tuple(p)
                yield a,b
                yield b,a


def check_arrows(cells, vertices, bound):
    """The target-dependent oriented incidence check of EdgeMap.lean."""
    unseen = set(spatial_arrows(bound))
    require(len(unseen)==4*len(cells),'wrong number of spatial edges')
    for x,y in cells:
        face = [vertices[x+i,y+j] for i,j in ((0,0),(1,0),(1,1),(0,1))]
        for arrow in zip(face,face[1:]+face[:1]):
            require(arrow in unseen,'wrong or duplicate spatial arrow')
            unseen.remove(arrow)
    require(not unseen,'missing spatial arrow')


def edge_lists(doc):
    _,__,dims = check(doc)
    part, = planar(doc['pieces'])
    _,counts,path = paper(part[0])
    P = len(path)
    turns = [2-counts[p] for p in path]
    require(sum(turns)==4 and set(turns)<={-1,0,1},'turn budget')
    output = []
    for bound,(seed,) in doc['targets']:
        frames = propagate(part,seed,bound,set())
        vertices = {}
        for (x,y),(p,u,v) in frames.items():
            for i,j in [(0,0),(1,0),(1,1),(0,1)]:
                a = x+i,y+j
                b = tuple(t+i*dx+j*dy for t,dx,dy in zip(p,u,v))
                require(vertices.setdefault(a,b)==b,'inconsistent joined vertex')
        # Keep the coordinates and their bounds in the same order, as in
        # the sorted triples in EdgeMap.lean. This changes no identifications.
        perm = sorted(range(3),key=bound.__getitem__)
        vertices = {v:tuple(pt[i] for i in perm) for v,pt in vertices.items()}
        check_arrows(frames,vertices,sorted(bound))
        q = [vertices[p] for p in path]
        degree = Counter(q)
        s = next(i for i,p in enumerate(q) if degree[p]==1)
        q = q[s:]+q[:s]
        edges = {(a,b):i for i,(a,b) in enumerate(zip(q,q[1:]+q[:1]))}
        require(len(edges)==P,'a directed cut edge is repeated')
        mate = [edges[b,a] for a,b in zip(q,q[1:]+q[:1])]
        maximum = {p:i for i,p in enumerate(q)}
        last = [maximum[p] for p in q]
        rec = dict(box=sorted(bound),start=s,mate=mate,last=last)
        validate(turns,rec)
        output.append(rec)
    require(sorted(tuple(r['box']) for r in output)==dims,'dimensions')
    return dict(turns=turns,records=output)


def validate(w,record):
    """Finite form of Valid plus checks on the ordering proved in Links.lean."""
    P,s = len(w),record['start']
    m,h = record['mate'],record['last']
    require(P>0 and 0<=s<P and len(m)==len(h)==P,'range')
    require(m[0]+1==P and h[0]==0,'root')
    mass = Counter()
    for i in range(P):
        require(0<=m[i]<P and i!=m[i] and m[m[i]]==i,'edge pairing')
        require(i<=h[i]<P and h[h[i]]==h[i],'last occurrence')
        require(h[(i+1)%P]==h[m[i]],'edge endpoint')
        mass[h[i]] += 2-w[(s+i)%P]
    require(set(mass.values())<={3,4},'sectors')
    require(sum(4-a for a in mass.values())==8,'angle deficit')
    require(all((h[i]==i)==(i==0 or m[i]<i) for i in range(P)),'descent count')
    order = {}
    for i,j in enumerate(h):
        if j in order:
            require(m[order[j]]+1==i,'vertex order')
        order[j] = i
    stack = []
    for i,x in enumerate(m):
        if x>i:
            stack.append(x)
        else:
            require(stack and stack.pop()==i,'matching is not nested')
    require(not stack,'unclosed pair')


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('seeds',type=Path)
    p.add_argument('--write',type=Path)
    args = p.parse_args()
    result = edge_lists(json.loads(args.seeds.read_text()))
    for rec in result['records']:
        print(' x '.join(map(str,rec['box'])), 'start',rec['start'],
              'unit pairs',len(rec['mate'])//2,'link classes',len(set(rec['last'])))
    if args.write:
        args.write.write_text(json.dumps(result,separators=(',',':'))+'\n')
