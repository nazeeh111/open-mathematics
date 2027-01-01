"""Independent checks for the interval results, including the published basin data.
Requires the pinned evidence files beside this script. Uses no paper code.
"""
from itertools import combinations, permutations
from pathlib import Path
from collections import Counter
if not __debug__:
    raise SystemExit("Enable assertions")

def read(name): return Path(__file__).with_name(name).read_text().splitlines()

def reachable(adj,root):
    visited={root}
    fringe=[root]
    while fringe:
        x=fringe.pop()
        for y in adj[x]-visited:
            visited.add(y)
            fringe.append(y)
    return visited

def strong(adj):
    vs=set(adj)
    rev={x:set() for x in adj}
    for x,ns in adj.items():
        for y in ns:
            rev[y].add(x)
    root=min(vs)
    return reachable(adj,root)==reachable(rev,root)==vs

def prime(adj):
    vs=set(adj)
    # For a fixed p, a module containing p is a set closed under the
    # implications b in M -> c in M when c distinguishes b and p.
    # On the remaining vertices, every nonempty successor-closed set
    # is the whole graph exactly when this implication graph is strong.
    for p in adj:
        graph={b:{c for c in vs-{p,b} if (p in adj[c]) != (b in adj[c])} for b in vs-{p}}
        if not strong(graph):
            return False
    return True

def cut(adj,left):
    right=set(adj)-left
    if len(left)<=len(right):
        sides=[{v for v in right if v in adj[u]} for u in left]
    else:
        sides=[{u for u in left if v in adj[u]} for v in right]
    sides=[s for s in sides if s]
    # Fix the smaller side's uncovered set. All its neighbors on
    # the other side must enter the cover, and that suffices.
    upper=min(len(sides)-len(U)+len(set().union(*U))
              for i in range(len(sides)+1) for U in combinations(sides,i))
    # Also find a matching attaining the cover bound by direct search.
    sides.sort(key=len)
    def match(h,used):
        if len(used)>=upper: return True
        if len(used)+len(sides)-h<upper: return False
        return (any(match(h+1,used|{z}) for z in sides[h]-used)
                or match(h+1,used))
    assert match(0,set())
    return upper

def graph(rows):
    n=len(rows)
    adj={u:{v for v in range(n) if r & (1<<v)} for u,r in enumerate(rows)}
    assert all(0<=r<1<<n and u not in adj[u] for u,r in enumerate(rows))
    assert all((i in adj[j])!=(j in adj[i]) for i,j in combinations(adj,2))
    assert strong(adj) and prime(adj)
    return adj

def basin(n):
    if n==18:
        bl,rl,*data,summary=read('score-basin-W.txt')
        cross=[]
    else:
        rl,bl,*cross=read('score-basin-harden-check.txt')
        *data,summary,last=read('score-basin-harden-all.txt')
        assert last=="root component 0 1 2"
    rows=list(map(int,rl.split()[1:]))
    assert len(rows)==n
    adj=graph(rows)
    base=int(bl.split()[-1])
    # Reverse rotation, tested on every directed comparison.
    prev={v:(v-1 if v%3 else v+2) for v in adj}
    assert all((w in adj[v])==(prev[w] in adj[prev[v]]) for v in adj for w in adj)
    changes={}
    for row in data:
        a,b,*p,d=map(int,row.split())
        if n==18: assert len(p)==1 and p[0]==base+d
        else: assert len(p)==2 and p[0]==1+d+p[1] and min(p)>=0
        for _ in range(3):
            assert b in adj[a] and (a,b) not in changes
            changes[a,b]=d
            a,b=prev[a],prev[b]
    assert len(data)*3==len(changes)==n*(n-1)//2
    assert [int(i) for i in summary.split()[1::2]]==[
        sum(d<0 for d in changes.values()),
        sum(d==0 for d in changes.values()),
        sum(d>0 for d in changes.values())]
    for line in cross:
        _,i,j,_,d=line.split()
        assert changes[int(i),int(j)]==int(d)
    return adj,base,changes

def survey(adj,base,changes):
    n=len(adj)
    assert set(changes)=={(u,v) for u in adj for v in adj[u]}
    order=sorted(adj,key=lambda u:(len(adj[u]),u))
    cuts=[cut(adj,set(order[:i])) for i in range(n+1)]
    print("n", n, "base", base, "dec", sum(v<0 for v in changes.values()), "ties", sum(v==0 for v in changes.values()))
    print("order",order)
    print("cuts",cuts)
    tally=Counter(); failures=[]
    for start in range(n):
        for stop in range(start+1,n+1):
            I=set(order[start:stop])
            k=max([1]+cuts[start:stop+1])
            scores={u:len(adj[u]&I)+.5*(u in I) for u in adj}
            g=max([0]+[scores[v]-scores[u] for u,v in changes])
            ret={(u,v):sum(z in adj[v] and u in adj[z] for z in I)
                 for u,v in changes}
            R=max(ret.values())
            assert g<=R<=3*g+8*k+4 and g<=len(I)<(1<<50)*k
            best=sorted(e for e in ret if ret[e]==R)
            worked=sum(changes[e]<0 for e in best)
            assert R>0
            tally["none" if worked==0 else "all" if worked==len(best) else "mixed"]+=1
            if not worked: failures.append((sorted(I),R,len(best), min(changes[e] for e in best)))
            if len(I)==n:
                print("whole k g R",k,g,R,"maximizers and after",[(e,base+changes[e]) for e in best])
                print("best total",min((base+d,e) for e,d in changes.items()))
                if n in (18,27):
                    roots=[(e,ret[e],base+changes[e]) for e in sorted(ret) if max(e)<3]
                    print("distinguished games",roots)
                    assert [v[0] for v in roots]==[(0,1),(1,2),(2,0)]
                    assert all(t>base for _,_,t in roots)
                    assert best==[(0,4),(1,5),(2,3)]
                    assert all(changes[e]<0 for e in best)
    print("intervals",tally, "count",sum(tally.values()), "failures", failures if n>15 else len(failures))
    assert sum(tally.values())==n*(n+1)//2
    if n in (18,27):
        assert sorted(V for V,*_ in failures)==[[0,1],[0,1,2],[1,2]]
        assert all(r==2 and d>0 for V,r,c,d in failures)
        assert (tally["all"],tally["mixed"],tally["none"])==((122,46,3) if n==18 else (228,147,3))

def small():
    entries=iter(read("windows-counts.txt"))
    for n in (11,15):
        adj=graph(list(map(int,next(entries).split()[3:])))
        base=int(next(entries).split()[1])
        next(entries)
        differences={}
        for _ in range(n*(n-1)//2):
            u,v,_,t,*_=map(int,next(entries).split())
            differences[u,v]=t-base
        next(entries)
        survey(adj,base,differences)

def paley(p):
    residues={i*i % p for i in range(1,p)}
    adj={i:{(i+d)%p for d in residues} for i in range(p)}
    for i,j in combinations(adj,2):
        assert ((j in adj[i])^(i in adj[j]))
        assert len(adj[i]&adj[j])==(p-3)//4
        assert len(set(adj)-{i,j}-adj[i]-adj[j])==(p-3)//4
        assert len((adj[i]^adj[j])-{i,j})==(p-1)//2
        u,v=(i,j) if j in adj[i] else (j,i)
        assert len({z for z in adj[v] if u in adj[z]})==(p+1)//4
    assert strong(adj) and prime(adj)
    return adj

def blocks(sizes):
    block=paley(11)
    assert block[0]=={1,3,4,5,9}
    vs=set(block)
    for k in range(4):
        for D in combinations(vs,k):
            live=vs-set(D)
            assert strong({i:block[i]&live for i in live})
    for i in vs:
        for j in block[i]:
            assert len({z for z in block[i] if j in block[z]})==2
        assert strong({v:block[v]&{i,(i+1)%11,(i+2)%11}
                       for v in {i,(i+1)%11,(i+2)%11}})
    # Tuple order is by group, then block, then residue.
    nodes=[(j,b,u) for j,t in enumerate(sizes) for b in range(-1,t)
           for u in range(1 if b<0 else 11)]
    def edge(left,right):
        i,b,u=left; j,c,v=right
        if b<0 or c<0:
            if i!=j: return i>j
            return c>=sizes[i]//2 if b<0 else b<sizes[i]//2
        diff=(sum(sizes[:j])+c)-(sum(sizes[:i])+b)
        if diff==0: return v in block[u]
        if diff==1: return (v-u)%11<3
        if diff==-1: return (u-v)%11>=3
        return diff<0
    adj={v:{w for w in nodes if w!=v and edge(v,w)} for v in nodes}
    assert all((v in adj[u])^(u in adj[v]) for u,v in combinations(nodes,2))
    assert strong(adj) and prime(adj)
    arcs={(i,j) for i in adj for j in adj[i]}
    assert all(any(j in adj[z] for z in adj[i]) for i,j in arcs)
    shift=lambda t: (t[0],t[1],(t[2]+1)%11) if t[1]>=0 else t
    assert all((shift(i),shift(j)) in arcs for i,j in arcs)
    for j,b in enumerate(sizes):
        s=(j,-1,0)
        group=[v for v in nodes if v[0]==j and v[1]>=0]
        I=set(group)
        assert len(I)==11*b and nodes[nodes.index(s)+1:nodes.index(s)+1+len(I)]==group
        for h in range(nodes.index(s)+1,nodes.index(s)+2+len(I)):
            rises=[(u,v) for u in nodes[:h] for v in nodes[h:] if v in adj[u] and u!=s and v!=s]
            assert any(all(i[:2]==(j,a) or w[:2]==(j,a) for i,w in rises) for a in range(b))
        lower=set(group[:len(group)//2]); upper=I-lower
        assert adj[s]&I==upper
        assert all(len(adj[v]&lower)>=11*b//2-3 for v in group[-11:])
        assert all(len(adj[v]&upper)<=3 for v in group[:11])
        old=max(len({z for z in adj[v]&I if u in adj[z]}) for u,v in arcs if u!=s and v!=s)
        ext=max(len({z for z in adj[v]&I if u in adj[z]}) for u,v in arcs if s in (u,v) and (u[0]!=j or v[0]!=j))
        assert old<=53 and ext<=3
        for side in (-1,1):
            outside=[v for v in nodes if (v[0]-j)*side>0]
            assert all(len({z for z in adj[v]&I if u in adj[z]})<=6
                       for u in outside for v in outside if u!=v)
        print("group",j,"size",b,"max returns avoiding s",old,"external s",ext)
    print("order",len(nodes),"passes block, cover, structural, shortcut, symmetry and boundary checks")

def selection():
    # For each abstract cut the head and tail are endpoints of different path pieces.
    # A small letter is a new vertex. Analyze expanded links as explicit edges.
    recipes=[
        ("ab","yb ax bs za"),("AB","yB Ax Bs zA"),("dC","yC ds Cx zd"),
        ("cdB","yB cx ds Bc zd"),("aDB","yB ax Da Bs zD"),
        ("aBD","yB ax BD Ds za"),("BDA","yB BA Ds Ax zD"),
        ("CDB","yC Cx DB Bs zD"),("DCB","yC Cx DB Bs zD"),
        ("DBC","yC Cx DB Bs zD"),("cDB","yB cx Dc Bs zD")]
    for word,recipe in recipes:
        cuts=[p for p in word if p.isupper()]
        edges=[("x","y")]
        origin="s"
        for c in cuts:
            edges.append((origin,c+"-"))
            origin=c+"+"
        edges.append((origin,"z"))
        for a,b in recipe.split():
            edges.append((a+"-" if a.isupper() else a,b+"+" if b.isupper() else b))
        vs={c for e in edges for c in e}|{c for c in word if c.islower()}
        assert len(edges)==len(vs) and all(len([1 for a,b in edges if a==v])==1 for v in vs)
        assert strong({v:{b for a,b in edges if a==v} for v in vs})
    branches=Counter()
    for order in permutations(range(1,8)):
        pos=order.index
        if any(pos(u)<pos(v) for u in (1,6) for v in (2,7)):
            branches["AB"]+=1
            continue
        if pos(4)<pos(2) or pos(4)>pos(6):
            direct=pos(4)<pos(2)
            trip=([k for k in order if k in (2,3,4)] if direct
                  else [8-k for k in reversed(order) if k in (4,5,6)])
            flag="direct" if direct else "reflected"
            branches[flag]+=1
            assert trip.index(4)<trip.index(2) and trip.index(3) in (0,1,2)
            assert ''.join({2:'B',3:'C',4:'D'}[v] for v in trip) in ('CDB','DCB','DBC')
            # If virtual, the cutting sequence without 3 is DB and only 4>3 is needed.
            assert [v for v in trip if v!=3]==[4,2]
        else:
            A,B=(1,2) if pos(4)<pos(1) else (6,7)
            assert pos(B)<pos(4)<pos(A) and B>A
            branches["BDA"]+=1
    print("abstract reconnections", len(recipes), "band branches",branches)

if __name__=="__main__":
    small()
    for n in (18,27): survey(*basin(n))
    blocks([2,4,2])
    for p in (3,7,11,19,23,31,43,47,59,67,71,79,83,103): paley(p)
    print("Paley properties checked for 14 primes")
    selection()
