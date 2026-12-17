"""Generate and replay the exact seven-sided examples with no path at the first apex."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from json import dumps
import argparse
from family import sides,data
from incidence import pairs,Completion

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def two(h):
    pts,D,_=data(h)
    Q=Completion(D,[p[:2] for p in pts[:-1]],0)
    for m2,_ in pairs(Q.X,Q.inc,False):
        if not all(m2[x]==Q.at[x] for x in (3,5)):
            continue
        W=Q.dual_tree(m2)
        if W is None:
            continue
        result,_=Q.trace(m2,W,Q.ears[0])
        rows={(i,j) if i<j else (j,i):walk if i<j else walk[::-1]
              for (i,j),walk in result}
        assert set(rows)=={(0,4),(1,2)}
        return D,rows,sorted(m2.items())
    raise AssertionError("no factor")


def expand(h):
    # Old rim 0,1,...,5. Replace triangle 10 (on side 5) by a
    # quadrilateral and append the three vertices d,e,y. The two
    # old rim sides in the quadrilateral join x to 5 and 0.
    D,rows,factor=two(h)
    n=len(set().union(*D))
    a,b,x=D[10]
    d,e,y=n,n+1,n+2
    assert (a,b,x)==(5,0,11)
    rim=list(range(6))+[y]
    s=len(D)-1
    # The offsets in the list are A,U,B,W,C,V.
    module=[(a,x,d),(d,a,y),(d,e,y),(d,e,x),(e,x,b),(e,b,y)]
    # Around the hexagon of triangles the order of the offsets is
    # 0,1,2,5,4,3 and the extra link is 2--3.
    Q=D[:10]+D[11:]+module
    row=rows[0,4]
    i=row.index(10)
    assert i>0 and i<len(row)-1
    assert {x,b}<=set(D[row[i-1]]) and {x,a}<=set(D[row[i+1]])
    def old(walk):
        assert 10 not in walk
        return [j-int(j>10) for j in walk]
    paths=[((0,6),old(row[:i])+[s+4,s+3,s+2,s+5]),
           ((1,2),old(rows[1,2])),
           ((4,5),old(row[i+1:][::-1])+[s,s+1])]
    return rim,Q,paths,factor


def lift(rim,D):
    """A harmonic drawing and integration across internal edges, all over Q."""
    n=len(set().union(*D))
    xy=dict(zip(rim,[(4,0),(2,3),(-2,3),(-4,0),(-2,-3),(1,-4),(3,-3)]))
    inner=sorted(set(range(n))-set(xy))
    adj=[set() for _ in range(n)]
    for t in D:
        for i,j in combinations(t,2):
            adj[i].add(j)
            adj[j].add(i)
    A=[]
    for v in inner:
        row=[len(adj[v]) if j==v else -int(j in adj[v]) for j in inner]
        A.append(list(map(Fraction,row+[sum(xy[i][k] for i in adj[v] if i in xy) for k in (0,1)])))
    for i,v in enumerate(inner):
        assert A[i][i]>0
        A[i]=[t/A[i][i] for t in A[i]]
        for j in range(len(A)):
            if j!=i and A[j][i]:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    xy.update({v:tuple(row[-2:]) for v,row in zip(inner,A)})
    def det(i,j,k):
        a,b=xy[i]
        c,d=xy[j]
        x,y=xy[k]
        return (c-a)*(y-b)-(x-a)*(d-b)
    left={}
    for f,t in enumerate(D):
        assert det(*t)
        for i,j in sides(t if det(*t)>0 else t[::-1]):
            assert (i,j) not in left
            left[i,j]=f
    assert {(i,j) for i,j in left if (j,i) not in left}==set(sides(rim))
    fl=[[] for f in D]
    for (i,j),f in left.items():
        if (j,i) in left:
            fl[f].append((i,j,left[j,i]))
    rows={0:[Fraction(0)]*n}
    queue=[0]
    for f in queue:
        for i,j,g in fl[f]:
            new=[z-det(i,j,k) for k,z in enumerate(rows[f])]
            if g not in rows:
                queue.append(g)
                rows[g]=new
            assert rows[g]==new
    assert len(queue)==len(D)
    w=[1+max(t[k] for t in rows.values()) for k in range(n)]
    assert min(w)>=1
    return [[Fraction(a,w[k]) for a in (*xy[k],1)] for k in range(n)]+[[Fraction(0)]*3]


def build(h):
    rim,D,paths,M=expand(h)
    xyz=lift(rim,D)
    P=len(xyz)-1
    m=len(D)
    sphere=D+[(i,j,P) for i,j in sides(rim)]
    # Travel along the ring in increasing order, replacing the
    # links indexed 1,4,6 by the corresponding expanded paths.
    extension={1:paths[1][1],4:paths[2][1],6:paths[0][1][::-1]}
    cycle=[]
    for i in range(7):
        cycle.extend([m+i]+extension.get(i,[]))
    for a in range(P):
        starts=[j for i,j in sides(cycle) if a in sphere[i] and a not in sphere[j]]
        if len(starts)==1:
            step=cycle.index(starts[0])
            cells=[sorted(set(sphere[k])|{a}) for k in cycle[step:]+cycle[:step] if a not in sphere[k]]
            return dict(h=h,points=[[str(t) for t in v] for v in xyz],rim=rim,disk=D,
                        paths=paths,original_matching=M,apex=a,cycle=cycle,cells=cells)
    raise AssertionError("no new apex")


def check(record):
    xyz=[tuple(map(Fraction,t)) for t in record['points']]
    n=len(xyz)
    rim=record['rim']
    disk=record['disk']
    m=len(disk)
    assert n==6*record['h']+10 and len(set(rim))==7 and m==2*n-11
    sphere=list(map(frozenset,disk+[(a,b,n-1) for a,b in sides(rim)]))
    def volume(a,b,c,d):
        v,w,z=([x-y for x,y in zip(xyz[i],xyz[a])] for i in (b,c,d))
        return sum(v[k]*(w[k-2]*z[k-1]-w[k-1]*z[k-2]) for k in range(3))
    assert len(set(sphere))==len(sphere)==2*n-4 and set().union(*sphere)==set(range(n))
    for f in sphere:
        test=[volume(*sorted(f),v) for v in range(n) if v not in f]
        assert min(test)>0 or max(test)<0
    # The distinct strictly supporting triangles saturate the facet bound.
    graph=[{j for j in range(m) if len(f&sphere[j])==2} for f in sphere[:m]]
    stack=[0]
    color={0:0}
    for v in stack:
        for w in graph[v]:
            if w not in color:
                stack.append(w)
                color[w]=1-color[v]
            assert color[v]!=color[w]
    assert len(color)==m and sum(1-2*x for x in color.values())==1
    assert all((a-b)%7 in (1,6) for f in disk for i,j in combinations(f,2)
               if i in rim and j in rim for a,b in [(rim.index(i),rim.index(j))])
    owners=[next(k for k in range(m) if {i,j}<=sphere[k]) for i,j in sides(rim)]
    assert [color[k] for k in owners]==[0]*5+[1]*2
    # White rim owners U,V and their common black neighbor force
    # a cycle under the hypothesis of a Hamiltonian path.
    u,v=owners[-2:]
    b,=graph[u]&graph[v]
    a,=graph[u]-{b}
    c,=graph[v]-{b}
    w,=graph[b]-{u,v}
    assert graph[u]=={a,b} and graph[v]=={b,c}
    assert graph[w]=={a,b,c} and len({a,b,c,u,v,w})==6
    def edge(i,j):
        return frozenset((i,j))
    edges={edge(m+i,m+(i+1)%7) for i in range(7)}
    visited=[]
    for (i,j),walk in record['paths']:
        edges.remove(edge(m+i,m+j))
        assert owners[i]==walk[0] and owners[j]==walk[-1]
        visited+=walk
        arc=[m+i]+walk+[m+j]
        edges.update(map(edge,arc,arc[1:]))
    assert sorted(visited)==list(range(m))
    order=record['cycle']
    assert sorted(order)==list(range(len(sphere)))
    assert {edge(i,j) for i,j in sides(order)}==edges
    assert all(len(sphere[i]&sphere[j])==2 for i,j in sides(order))
    a=record['apex']
    start,=[i for i,x in enumerate(order) if a not in sphere[x] and a in sphere[order[i-1]]]
    cells=list(map(frozenset,record['cells']))
    assert [sphere[i]|{a} for i in order[start:]+order[:start] if a not in sphere[i]]==cells
    assert all(len(X&Y)==3 for X,Y in zip(cells,cells[1:]))
    co=defaultdict(list)
    total=0
    for T in cells:
        assert len(T)==4 and volume(*T)
        total+=abs(volume(*T))
        for i in T:
            co[T-{i}].append(volume(*sorted(T-{i}),i))
    assert {f for f,r in co.items() if len(r)==1}==set(sphere)
    assert all(len(q)==1 or (len(q)==2 and q[0]*q[1]<0) for q in co.values())
    assert total==sum(abs(volume(*sorted(t),n-1)) for t in sphere)
    print('heptagon',record['h'],'vertices',n,'triangles',m,'apex',a,'cells',len(cells),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--emit',action='store_true')
    opt=parser.parse_args()
    for h in (1,2,3,4):
        obj=build(h)
        check(obj)
        file=Path(__file__).with_name('seven%d.json'%h)
        text=dumps(obj,separators=(',',':'))+'\n'
        if opt.emit:
            file.write_text(text)
        else:
            assert file.read_text()==text
