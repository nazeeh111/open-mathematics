#!/usr/bin/env python3
"""Standalone positive witness checker. No calls to the constructor."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys

SPECS = {8:(3,"pentagons","unit"), 12:(5,"mixed","unit"),
         16:(3,"sevens","unit"), 32:(3,"sevens","signed")}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def pair(i,j):
    return tuple(sorted([i,j]))


def edges_of(seq):
    return [pair(v,seq[i-1]) for i,v in enumerate(seq)]


def graph(c):
    r,mode,_ = SPECS[c]
    require(gcd(c,r)==1, "not two Hamilton cycles")
    circles=[[x*t%c for x in range(c)] for t in (1,r)]
    links=[]
    for circle in circles:
        links.extend(pair(u,v) for u,v in zip(circle,circle[1:]+circle[:1]))
    links.extend((i,i+c//2) for i in range(c//2))
    require(len(set(links))==len(links),"duplicate link")
    sizes=[7 if mode=="sevens" or (mode=="mixed" and i%3==0) else 5 for i in range(c)]
    n=sum(sizes)
    contacts = []
    private = []
    all_edges = set()
    start=0
    for i,s in enumerate(sizes):
        V=list(range(start,start+s))
        E=set(combinations(V,2))
        if s==7:
            E.difference_update(edges_of(V))
        cuts={}
        for k,link in enumerate(e for e,p in enumerate(links) if i in p):
            j=(3*(k-i))%5
            v=V[j]
            w=V[(j+(s-3)//2)%s]
            e=pair(v,w)
            E.remove(e)
            cuts[link]=e
            E.update(((v,n+link),(w,n+link)))
        require(len(cuts)==5 and len(E)==2*s+5,"local edges")
        all_edges.update(E)
        contacts.append(cuts)
        private.append(V)
        start+=s
    return sorted(all_edges),contacts,private,links,circles


def connected_after_deletions(adj):
    # Traverse from the lowest surviving vertex for every deleted set.
    n=len(adj)
    masks=[sum(1<<w for w in ns) for ns in adj]
    allbits=(1<<n)-1
    count=0
    for i,j in [(-1,-1),*((x,-1) for x in range(n)),*combinations(range(n),2)]:
        want=allbits
        if i>=0: want ^= 1<<i
        if j>=0: want ^= 1<<j
        s=want & -want
        todo=s
        while todo:
            b=todo & -todo
            new=masks[b.bit_length()-1] & want & ~s
            todo=(todo^b)|new
            s|=new
        require(s==want, "vertex cut")
        count+=1
    return count


def components(vertices, edges, h=None):
    # Also solve the vertex bit equations if weights are supplied.
    label={}
    val={}
    adj={i:[] for i in vertices}
    for e in edges:
        a,b=e
        if a in adj and b in adj:
            k=0 if h is None else h[e]
            adj[a].append((b,k))
            adj[b].append((a,k))
    num=0
    for v in adj:
        if v in label: continue
        todo=[v]
        label[v]=num
        val[v]=0
        num+=1
        for x in todo:
            for y,w in adj[x]:
                if y in label:
                    require(val[x]^val[y]==w,"unbalanced component")
                else:
                    val[y]=val[x]^w
                    label[y]=label[x]
                    todo.append(y)
    return label,num,val


def independent(rows):
    # Pivot by symmetric difference of finite sets of column names.
    work=[r.copy() for r in rows if r]
    rank=0
    while work:
        r=work.pop()
        x=min(r)
        work=[(s^r if x in s else s) for s in work]
        work=[s for s in work if s]
        rank+=1
    return rank


def kernel(n,E,h,I):
    L=set(I)
    R=set(range(n))-L
    require(len(L)==len(I) and len(L)+len(R)==n, "invalid independent set")
    u,k,_=components(L,E)
    v,m,y=components(R,E,h)
    M=[set() for _ in range(m)]
    H=set()
    count=0
    for a,b in E:
        if a in R and b in R:
            count+=1
            continue
        if a in R: a,b=b,a
        if b in R: M[v[b]]^={u[a]}
        if h[pair(a,b)]^y.get(b,0):
            H^={u[a]}
    rho=independent(M)
    require(independent(M+[H])==rho,"weight does not vanish on the kernel")
    delta=k-rho+count-len(R)+m-1
    require(delta==n-2*len(L),"dependent paired forms")
    return delta


def check(c,rec):
    E,inc,V,links,cycles=graph(c)
    require(rec["case"]==[c,*SPECS[c]],"wrong problem")
    require(rec["edges"]==list(map(list,E)),"wrong graph")
    n=len(E)//2
    q=sum(map(len,V))
    adj=[set() for _ in range(n)]
    for a,b in E:
        require(0<=a<b<n,"not simple")
        adj[a].add(b)
        adj[b].add(a)
    require(all(len(x)==4 for x in adj),"degree")
    require(not any(adj[a]&adj[b] for a,b in E),"triangle")
    for p in V:
        S=set(p)
        require(sum((len(adj[i]&S)+1)//2 for i in range(n) if i not in S)==5,"sigma")
    wt=int(rec["weights"],16)
    want=(1<<len(E))-1
    if SPECS[c][-1]=="signed":
        want=sum(1<<i for i in range(len(E)) if (i*(i+11)+31)%43 in range(19))
        want^=want.bit_count()%2
    require(wt==want,"weight")
    h={e:(wt>>i)&1 for i,e in enumerate(E)}
    seen=Counter()
    for seq in rec["cycles"]:
        require(3<=len(seq)==len(set(seq)),"repeated vertex")
        rows=edges_of(seq)
        require(all(e in h for e in rows),"missing edge")
        require(not sum(h[e] for e in rows)%2,"odd weight")
        seen.update(rows)
    require(seen==Counter(E),"not a partition")
    layers=int(rec["layer"],16)
    require(0<=layers<1<<len(E),"layers")
    for color in (0,1):
        F=[e for j,e in enumerate(E) if (layers>>j)&1==color]
        require(all(d%2==0 for d in Counter(y for e in F for y in e).values()),"layer parity")
        components(range(n),F,h)
    delta=kernel(n,E,h,rec["sites"])
    require(2*delta==c-4,"deficiency")
    # Check the pivot columns and the local certificates independently.
    dev=set(range(len(links)))-set(range(c-1))
    fixed=set(range(c,2*c-1))
    extra=sorted(dev-fixed)
    pivots=rec["pivots"]
    require(len(set(pivots))==len(pivots)==len(extra) and
            all(p in links[e] for p,e in zip(pivots,extra)),"pivots")
    require(len(rec["chosen"])==c,"local data")
    picks={q+e for e in dev}
    U=cycles[1]
    spur=[]
    for e in extra:
        left,right=sorted(map(U.index,links[e]))
        spur.append({e}|set(range(c+left,c+right)))
    B=set(rec["adjustment"])
    require(B<=dev,"adjustment")
    col=[]
    for i,S in enumerate(V):
        choice=[S[x] for x in rec["chosen"][i]]
        picks.update(choice)
        edges={e for e in E if e[0] in S and e[1] in S}
        loc={e:h[e] for e in edges}
        for j,(a,b) in inc[i].items():
            loc[a,b]=h[a,q+j]^h[b,q+j]^int(j in B)
        require(sum(loc.values())%2==0, "odd local weight")
        W=set(S)-set(choice)
        cycle={e for e in loc if set(e)<=W}
        while True:
            leaves={v for v,d in Counter(i for e in cycle for i in e).items() if d==1}
            if not leaves: break
            cycle={e for e in cycle if leaves.isdisjoint(e)}
        require(len(set(choice))*2+1==len(S) and len(cycle) in (len(W)-1,len(W)),"shape")
        require(components(choice,loc)[1]==1 and components(W,loc)[1]==1 and
                sum(set(e)<=W for e in loc)==len(W),"not a kernel generator")
        require(sum(loc[e] for e in cycle)%2==0,"bad local choice")
        if i in pivots:
            row={j for j,z in enumerate(spur) if sum(edge in cycle
                for v,edge in inc[i].items() if v in z)%2}
            col.append(row)
            require(sum(1<<j for j in row)==rec["columns"][pivots.index(i)], "wrong column")
    require(picks==set(rec["sites"]),"incorrect global family")
    require(independent(col)==len(extra),"singular pivot choice")
    removed=connected_after_deletions(adj)
    return n,len(E),len(picks),delta,len(rec["cycles"]),removed


def main():
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/"witness"
    tag=sha256((Path(__file__).resolve().parent/"construct.py").read_bytes()).hexdigest()
    print("parts vertices edges selected deficiency cycles deletion_sets")
    for c in SPECS:
        obj=json.loads((folder/f"network-{c}.json").read_bytes())
        require(obj["tag"]==tag,"constructor version")
        print(c,*check(c,obj),flush=True)


if __name__=="__main__":
    main()
