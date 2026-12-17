"""Check the saved rational examples without importing the constructor."""
from itertools import combinations
from pathlib import Path
from collections import defaultdict
from json import loads

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def intervals(sphere,tri,apex,cells):
    """Recover the oriented path in the order following the deleted interval."""
    start,=[i for i,label in enumerate(sphere)
            if apex not in tri[label] and apex in tri[sphere[i-1]]]
    s=sphere[start:]+sphere[:start]
    assert all(apex not in tri[i] for i in s[:len(cells)])
    assert all(apex in tri[i] for i in s[len(cells):])
    assert [tri[i]|{apex} for i in s[:len(cells)]]==cells


def incidence(row,tri,col,walks,sphere):
    """Reconstruct the white tree and the entire cycle, independently of its order."""
    m=len(col)
    shift=row['shift']
    assert shift in (0,1)
    rim=[(shift+i)%6 for i in range(6)]
    center=frozenset(rim[::2])
    ears=[frozenset(rim[i:i+3]) for i in (0,2)]+[frozenset([rim[4],rim[5],rim[0]])]
    T=tri[:m]+[center]+ears
    assert len(set(T))==m+4
    G={i:{j for j,t in enumerate(T) if len(t&u)==2} for i,u in enumerate(T)}
    assert all(len(q)==3 for q in G.values())
    black={i for i,c in col.items() if c==col[0]}
    white=set(G)-black-{m}
    assert all(G[i]<=white for i in black|{m}) and all(G[i]<=black|{m} for i in white)
    sites=set().union(*T)-center
    matches=row['second_matching']
    assert {i for i,j in matches}==sites and {j for i,j in matches}==black
    assert len(matches)==len(sites)==len(black)
    W={i:[] for i in white}
    for i,j in matches:
        assert i in T[j]
        a,b=[k for k in G[j] if i in T[k]]
        W[a].append((b,j))
        W[b].append((a,j))
    root=row['root_ear']
    assert root in (m+1,m+2,m+3)
    dist={root:0}
    for depth in range(len(white)):
        step={j:depth+1 for i in dist if dist[i]==depth for j,_ in W[i] if j not in dist}
        dist.update(step)
        if not step:
            break
    assert set(dist)==white and len(matches)==len(white)-1
    deleted={(root,m)}
    for i in white-{root}:
        f,=[f for j,f in W[i] if dist[j]<dist[i]]
        deleted.add((i,f))
    assert {j for _,j in deleted}==black|{m}
    use={frozenset([i,j]) for i in white for j in G[i] if (i,j) not in deleted}
    assert len(use)==len(T)
    reported=set()
    for (a,b),chain in walks:
        for k,i in ((a,chain[0]),(b,chain[-1])):
            assert 0<=k<6 and 0<=i<m and tri[m+k]=={k,(k+1)%6,len(row['points'])-1}
            ear,=[j for j in range(m+1,m+4) if i in G[j]]
            reported.add(frozenset([ear,i]))
        reported.update(frozenset([i,j]) for i,j in zip(chain,chain[1:]))
    assert {e for e in use if min(e)<m}==reported
    # Check the actual replacement of two links on the six new triangles.
    ring={frozenset([m+k,m+(k+1)%6]) for k in range(6)}
    for (a,b),chain in walks:
        ring.remove(frozenset([m+a,m+b]))
        route=[m+a]+chain+[m+b]
        ring.update(frozenset([i,j]) for i,j in zip(route,route[1:]))
    assert ring=={frozenset([i,j]) for i,j in zip(sphere,sphere[1:]+sphere[:1])}


def other_diagonal(h,tri,facets):
    u=6*h
    Q=frozenset(u+i for i in (0,1,2,4))
    assert Q in facets
    inner=[frozenset(u+i for i in t) for t in [(2,3,4),(1,2,4),(0,1,4),(0,4,5)]]
    for j in reversed(range(h)):
        k=12*j
        front=[tri[k+i] for i in (4,3,2,1,0,11,10,9)]
        back=[tri[k+i] for i in (5,6,7,8)]
        inner=front+inner[::-1]+back
    assert len(inner)==len(set(inner))==len(tri)
    assert set(inner)=={t for t in tri if not t<=Q}|{Q-{u},Q-{u+2}}
    assert all(len(t&s)==2 for t,s in zip(inner,inner[1:]))
    assert {2,3}<=inner[0] and {4,5}<=inner[-1]


def verify(row):
    p=row['points']
    n=len(p)
    assert n==6*row['h']+7 and len(set(map(tuple,p)))==n
    assert all(type(c) is int for t in p for c in t) and all(len(t)==3 for t in p)
    V=set(range(n))

    def cross(t):
        a,b,c=[p[i] for i in t]
        v=[u-z for u,z in zip(b,a)]
        w=[u-z for u,z in zip(c,a)]
        return tuple(v[j-2]*w[j-1]-w[j-2]*v[j-1] for j in range(3))

    def side(t,x):
        return sum(u*(a-b) for u,a,b in zip(cross(t),p[x],p[t[0]]))

    facets=set()
    for t in combinations(range(n),3):
        normal=cross(t)
        assert any(normal)
        z=[sum(u*v for u,v in zip(normal,p[i])) for i in range(n)]
        if z[t[0]] in (min(z),max(z)):
            facets.add(frozenset(i for i,q in enumerate(z) if q==z[t[0]]))
    assert len(facets)==2*n-4-int(row['one_quadrilateral'])
    vtxsets=list(map(frozenset,row['disk']+row['cap']))
    assert len(vtxsets)==len(set(vtxsets))==2*n-4
    assert set().union(*facets)==V
    assert all(len([f for f in facets if t<=f])==1 and len(t)==3 for t in vtxsets)
    for f in facets:
        pieces=[t for t in vtxsets if t<=f]
        assert len(pieces)==len(f)-2 and 3<=len(f)<=4
        if len(pieces)==2:
            a,b=pieces
            i,j=sorted(a&b)
            k,=a-b
            l,=b-a
            # Every corner must be extreme and the diagonal internal.
            x=next(iter(V-f))
            assert side([i,j,k],x)*side([i,j,l],x)<0
            assert side([k,l,i],x)*side([k,l,j],x)<0
    assert sum(len(f)==4 for f in facets)==int(row['one_quadrilateral'])
    sphere=row['cycle']
    assert sorted(sphere)==list(range(2*n-4))
    assert all(len(vtxsets[i]&vtxsets[j])==2 for i,j in zip(sphere,sphere[1:]+sphere[:1]))

    m=len(row['disk'])
    assert len(row['cap'])==6 and all((i>=m)==(n-1 in t) for i,t in enumerate(vtxsets))
    adj={i:[j for j in range(m) if len(vtxsets[i]&vtxsets[j])==2] for i in range(m)}
    queue=[0]
    col={0:0}
    for i in queue:
        for j in adj[i]:
            if j not in col:
                col[j]=1-col[i]
                queue.append(j)
            assert col[j]!=col[i]
    assert len(col)==m and abs(sum(2*q-1 for q in col.values()))==2
    assert len(row['paths'])==2
    walked=[]
    ends=[]
    for (a,b),walk in row['paths']:
        assert type(a) is type(b) is int and 0<=a<6 and 0<=b<6
        assert (a-b)%6 in (1,5)
        for z,f in [(a,walk[0]),(b,walk[-1])]:
            assert {z,(z+1)%6}<=vtxsets[f]
        ends.extend([a,b])
        assert all(j in adj[i] for i,j in zip(walk,walk[1:]))
        walked.extend(walk)
    assert sorted(walked)==list(range(m)) and len(set(ends))==4

    apex=row['apex']
    cells=list(map(frozenset,row['cells']))
    assert len(cells)==len(set(cells))
    assert set(cells)=={t|{apex} for t in vtxsets if apex not in t}
    assert all(len(c&d)==3 for c,d in zip(cells,cells[1:]))
    intervals(sphere,vtxsets,apex,cells)
    incidence(row,vtxsets,col,row['paths'],sphere)
    if row['one_quadrilateral']:
        other_diagonal(row['h'],vtxsets[:m],facets)
    inc=defaultdict(list)
    v=0
    for q in cells:
        assert len(q)==4 and q<=V
        a,b,c,d=sorted(q)
        vol=abs(side([a,b,c],d))
        assert vol>0
        v+=vol
        for w in q:
            f=sorted(q-{w})
            inc[frozenset(f)].append(side(f,w))
    assert set(t for t in inc if len(inc[t])==1)==set(vtxsets)
    assert all(len(q)==1 or len(q)==2 and q[0]*q[1]<0 for q in inc.values())
    # Volume from cones based at a different corner.
    assert sum(abs(side(sorted(t),0)) for t in vtxsets)==v
    return (n,len(facets),m,apex,len(cells))


if __name__=='__main__':
    for h in range(1,5):
        for suffix in 'qs':
            filename=Path(__file__).with_name('h%d%s.json'%(h,suffix))
            data=loads(filename.read_bytes())
            assert data['h']==h and data['one_quadrilateral']==(suffix=='q')
            print(filename.name,*verify(data))
            if h==1 and suffix=='s':
                # A second, valid boundary cycle is incompatible with this
                # apex. It must fail even with the original valid cells.
                alt=[0,1,2,3,13,12,14,7,8,20,19,6,5,4,18,17,16,21,10,9,15,11]
                tri=list(map(frozenset,data['disk']+data['cap']))
                assert sorted(alt)==list(range(len(tri)))
                assert all(len(tri[k]&tri[alt[i-1]])==2 for i,k in enumerate(alt))
                try:
                    intervals(alt,tri,data['apex'],list(map(frozenset,data['cells'])))
                except (ValueError,AssertionError):
                    print("unrelated cycle rejected")
                else:
                    raise AssertionError("mismatched interval accepted")
                for j,k in [(0,0),(0,1),(1,0),(1,1)]:
                    modified=loads(filename.read_bytes())
                    modified['paths'][j][0][k]+=6
                    try:
                        verify(modified)
                    except AssertionError:
                        continue
                    raise AssertionError("interior site accepted as a contact")
                print("four off-rim contact mutations rejected")
