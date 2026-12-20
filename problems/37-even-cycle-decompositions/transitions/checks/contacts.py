"""Independent checks for the example and the rank bound. Standard library only."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json


def edge(x,y):
    return min(x,y),max(x,y)


def path_edges(p):
    return [edge(x,y) for x,y in zip(p,p[1:])]


def family(t):
    adj=[(x,y) for x,y in combinations(range(t),2) if min(y-x,t-(y-x)) in (1,2)]
    z={e:5*t+i for i,e in enumerate(adj)}
    pieces=[]
    for i in range(t):
        paths={}
        for a,b in combinations(range(5),2):
            d={(0,1):-2,(2,3):-1,(2,4):1,(3,4):2}.get((a,b))
            mid=() if d is None else (z[edge(i,(i+d)%t)],)
            paths[a,b]=(5*i+a,)+mid+(5*i+b,)
        pieces.append(paths)
    owner={}
    for i,piece in enumerate(pieces):
        for path in piece.values():
            for e in path_edges(path):
                assert e not in owner
                owner[e]=i
    return owner,pieces,z


def neighbours(n,edges):
    adj=[set() for _ in range(n)]
    for x,y in edges:
        assert 0<=x<y<n and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(a)==4 for a in adj)
    assert all(adj[x].isdisjoint(adj[y]) for x,y in edges)
    return adj


def rank(vectors):
    basis={}
    for v in vectors:
        while v:
            b=v.bit_length()
            if b in basis:
                v^=basis[b]
            else:
                basis[b]=v
                break
    return len(basis)


def family_checks(t,small_cuts):
    owner,pcs,z=family(t)
    n=7*t
    nb=neighbours(n,owner)
    # Fundamental triangles of K5 lift to even edge sets. Identify the local
    # even 4-bit word modulo (1,1,1,1) by the differences of its first 3 bits.
    vals=[]
    for paths in pcs:
        for a,b in combinations(range(1,5),2):
            edges={e for pair in [(0,a),(0,b),(a,b)] for e in path_edges(paths[pair])}
            v=0
            for u,adj in enumerate(nb):
                f,g,h,k=(edge(u,y) in edges for y in sorted(adj))
                assert not (f^g^h^k)
                v|=(f^g)<<(2*u)
                v|=(f^h)<<(2*u+1)
            vals.append(v)
    assert rank(vals)==6*t-1
    assert all(rank((v>>(10*i))&1023 for v in vals)==5 for i in range(t))
    assert all(rank((v>>(2*u))&3 for v in vals)==1 for u in z.values())
    print('t',t,'lift rank',rank(vals),'private ranks 5, contact ranks 1')
    if not small_cuts:
        return
    # Each mixed private K5 forces >=4 crossings on its edge-disjoint paths.
    # Enumerate all colourings with at most one mixed copy. For each private
    # colouring, convolve both choices for every contact (no cut argument on M).
    hist=Counter()
    for mixed in range(-1,t):
        options=[range(1,31) if i==mixed else (0,31) for i in range(t)]
        for words in product(*options):
            if words[0]&1:
                continue
            side={u for u in range(5*t) if words[u//5]>>(u%5)&1}
            direct=sum(len(nb[u].difference(side).difference(z.values())) for u in side)
            if direct>6:
                continue
            dp={(len(side),direct):1}
            for w in z.values():
                m=len(nb[w]&side)
                nd=Counter()
                for (s,b),count in dp.items():
                    if b+m<=6:
                        nd[s,b+m]+=count
                    if b+4-m<=6:
                        nd[s+1,b+4-m]+=count
                dp=nd
                if not dp:
                    break
            for (s,b),count in dp.items():
                if s:
                    hist[min(s,n-s),b]+=count
    assert hist=={(1,4):n,(2,6):2*n},hist
    print('t',t,'proper cuts up to 6 by (small shore, boundary)',dict(hist))


def check_splice():
    owner,pcs,z=family(6)
    deleted=z[0,1]
    assert deleted==30
    # Rebuild the intact torus, then perform all substitutions at endpoints.
    expected={}
    def put(x,y,key):
        e=edge(x,y)
        assert x!=y and e not in expected
        expected[e]=key
    def lift(r,u):
        assert u!=deleted
        return 48+41*r+u-int(u>deleted)
    for r in range(8):
        for (x,y),i in owner.items():
            if deleted not in (x,y):
                put(lift(r,x),lift(r,y),(r,i))
    def port(r,c,direction):
        if c:
            return 6*r+c-1
        return lift(r,dict(W=2,N=4,E=7,S=8)[direction])
    for r,c in product(range(8),range(7)):
        put(port(r,c,'E'),port(r,(c+1)%7,'W'),'torus')
        put(port(r,c,'S'),port((r+1)%8,c,'N'),'torus')
    assert len(expected)==752
    nb=neighbours(376,expected)
    for r in range(8):
        shore=set(range(48+41*r,48+41*(r+1)))
        assert sum(len(nb[u]-shore) for u in shore)==4
        seen=set()
        todo=[min(shore)]
        while todo:
            x=todo.pop()
            seen.add(x)
            todo.extend((nb[x]&shore)-seen)
        assert seen==shore
    words=json.loads(Path(__file__).with_name('cycles.json').read_text())
    got=Counter()
    short=Counter()
    long=[]
    for p in words:
        assert len(p)>=4 and len(p)%2==0 and len(set(p))==len(p)
        assert all(type(v) is int and 0<=v<376 for v in p)
        es=path_edges(p+[p[0]])
        got.update(es)
        keys={expected[e] for e in es}
        if 'torus' in keys:
            long.append(frozenset(es))
        else:
            assert len(keys)==1
            short[len(p)]+=1
    assert got==Counter(expected.keys())
    assert short=={4:96,6:24}
    def take(word):
        long.remove(frozenset(path_edges(word+[word[0]])))
    vertical=[]
    for r in range(8):
        h=[lift(r,v) for v in (2,0,3,z[0,2],10,12,z[1,2],7)]
        v=[lift(r,v) for v in (4,z[0,2],11,13,z[1,2],9,5,8)]
        assert set(h)&set(v)=={lift(r,z[0,2]),lift(r,z[1,2])}
        take(h+list(range(6*r,6*r+6)))
        vertical+=v
    take(vertical)
    for c in range(6):
        take([6*r+c for r in range(8)])
    assert not long
    print('Independent splice',len(nb),'vertices',len(got),'edges',len(words),'cycles')
    print('All 120 internal cycles have one private owner, all 15 torus cycles matched')
    # Check every unordered vertex pair directly by bitset flood fill.
    adj=[sum(1<<v for v in a) for a in nb]
    all_vertices=(1<<376)-1
    count=0
    for i,j in combinations(range(376),2):
        live=all_vertices^(1<<i)^(1<<j)
        queue=live&-live
        unseen=live^queue
        while queue and unseen:
            bit=queue&-queue
            new=unseen&adj[bit.bit_length()-1]
            unseen^=new
            queue=(queue^bit)|new
        assert not unseen
        count+=1
    print(count,'pairs deleted, all connected')


for t in [6,8,10,16,30]:
    family_checks(t,t<=8)
check_splice()
