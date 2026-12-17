"""Read actual edge partitions, then check every required contact assignment."""
from collections import Counter
from functools import cache
from itertools import combinations,zip_longest
from pathlib import Path
import gzip
import json
import runpy
import sys

HERE=Path(__file__).resolve().parent
v=runpy.run_path(str(HERE/'link-replay.py'))
pair,require,partition,route=(v[k] for k in ('pair','require','partition','route'))
decode,fork,terminal_graphs,repeats=(v[k] for k in ('decode','fork','terminal_graphs','repeats'))

# A bit in each integer stands for one complete terminal graph.
@cache
def ambient(k):
    graphs=terminal_graphs(k)
    N=len(graphs)
    # Byte packing in blocks then convert to ints.
    valid=(1<<N)-1
    has={e:int.from_bytes(bytes(sum(int(e in W)<<j for j,W in enumerate(graphs[p:p+8])) for p in range(0,N,8)), 'little') for e in combinations(range(6-k),2)}
    return valid,has,graphs

def choose(T,M,S):
    allg,A,G=ambient(len(M)); k=len(M)
    P=list(M)+[(u,)for u in T if u not in sum(M,())]
    label={v:i for i,part in enumerate(P) for v in part}
    def lookup(x,y):return A[pair(label[x],label[y])]
    def any_of(seq):
        w=0
        for h in seq:w|=h
        return w
    ok=0
    bysplit={}
    folded={}
    for (X,Y),b in S:
        double=[e for e in M if (e[0] in X)==(e[1] in X)]
        if double:
            if len(double)>1:continue
            (a,c),=double
            if b[a]!=b[c]:continue
            third=next(v for v in (X if a in X else Y) if v not in (a,c))
            allowed=allg^lookup(a,third)
            incident=any_of(lookup(a,v) for v in T if v not in (a,c))
            ok|=allowed&(allg if k==2 else incident)
            top=folded.setdefault((a,c),{})
            ok|=allowed&any_of(u for i,u in top.items() if i!=third)
            top[third]=allowed
            if ok==allg:return True
            continue
        if not any(b.values()):continue
        satisfied=allg
        # Variables for the unbalanced triangles and their edge sets.
        bad=[]
        for j,row in enumerate([X,Y]):
            for a,c in combinations(row,2):
                if b[a]==b[c]:
                    i,l=label[a],label[c]
                    bad.append((lookup(a,c),{pair(i,l),pair(i,6+j),pair(l,6+j)}))
        for a,c in M:
            if b[a]==b[c]:
                i=label[a]
                bad.append((allg,{(i,6),(i,7),(6,7)}))
        for (u,e),(v,f) in combinations(bad,2):
            if not e&f:satisfied&=~(u&v)
        for (u,_),(v,_),(w,_) in combinations(bad,3):satisfied&=~(u&v&w)
        old=bysplit.get((X,Y),0)
        bits=satisfied&~old
        if not bits:continue
        bysplit[X,Y]=old|bits
        if k:ok|=bits
        else:
            ok|=bits&any_of(z for key,z in bysplit.items() if key!=(X,Y))
        if ok==allg:return True
    missing=allg^ok
    if not k:
        for key,v in bysplit.items():
            a,b=key
            levels=[allg]+[0]*4
            for x in a:
                for y in b:
                    z=lookup(x,y)
                    for j in range(4,0,-1):levels[j]|=levels[j-1]&z
            missing&=~(v&levels[4])
    require(not missing, "uncovered order-ten contact graph")
    return True


def enlarged(g,E,M,record):
    source,extra,rows=json.loads(record)
    require(g==source and M==tuple(map(tuple,extra)), "wrong enlargement")
    left=[x for x in range(6) if all(x not in p for p in M)]
    positions=left+[9,9,10,10]
    H=E|{(j,9+i) for i,p in enumerate(M) for j in p}
    require(len(H)==19 and len(left)==2,"enlarged size")
    def leg(p,ids):
        require(len(p)==len(set(p))>=1,"enlarged path repeats")
        require(sorted([p[0],p[-1]])==sorted(positions[i] for i in ids),"enlarged ends")
    patterns=set()
    for X,Y,a,b,paths in rows:
        require(sorted(X+Y)==list(range(6)) and len(X)==len(Y)==3,"enlarged ports")
        require(len(a)==len(b)==3 and sum(a)%2==sum(b)%2==0 and set(a+b)<={0,1},"enlarged sign")
        require(len(paths)==9,"enlarged chart")
        for z,(p,q,r,C) in enumerate(paths):
            j,k=divmod(z,3)
            leg(p,set(X)-{X[j]})
            leg(q,set(Y)-{Y[k]})
            leg(r,(X[j],Y[k]))
            require(set(p).isdisjoint(q),"enlarged collision")
            require((len(p)-1)%2==a[j] and (len(q)-1)%2==b[k]
                    and len(r)%2==(a[j]^b[k]),"enlarged parity")
            partition(H,[p,q,r],C)
        patterns.update([frozenset(X),frozenset(Y)])
    require(all(frozenset((i,2,3)) in patterns for i in range(2)),"missing enlarged partition")


def odd_path(T,E,row):
    slot,*rest=row
    require(len(slot)==3 and len(rest)==3,"long route length")
    x,y,h=map(int,slot)
    require(0<=x<y<6 and h in (0,3,5,6),"long route sign")
    A=[u for j,u in enumerate(T) if j not in (x,y)]
    weights=dict(zip(A,[0,h%2,(h>>1)%2,h>>2]))
    for j,line in enumerate(rest):
        P,Q,R,*C=[[ord(c)-97 for c in item] for item in line.split(',')]
        route(P,{T[x],T[y]})
        route(Q,{A[0],A[j+1]})
        route(R,set(A)-{A[0],A[j+1]})
        require(not len(P)%2 and set(P).isdisjoint(Q+R),"long path collision or parity")
        for w in [Q,R]:
            require((len(w)-1)%2==weights[w[0]]^weights[w[-1]],"incorrect pair sum")
        partition(E,[P,Q,R],C)
    return {T[x],T[y]},weights


def separate(g,E,T,M,line):
    name,extra,rows=json.loads(line)
    require(name==g and not extra and len(rows)==len(M)==1,"alternate order-twelve row")
    (X,Y),a=fork(E,T,rows[0])
    (x,y),=M
    require((x in X)!=(y in X) and any(a.values()),"alternate split")
    risk=int(a[x]==a[y])
    for U in [X,Y]:
        i,j=set(U)-{x,y}
        risk+=int(a[i]==a[j])
    require(risk<=1,"possible unbalanced triangles")


def verify(short,long,proof,large):
    count=Counter()
    extras=iter(proof)
    augmented=[]
    with open(short) as cores,open(HERE/'links.jsonl') as old:
        for entry,row in zip_longest(cores,old):
            require(entry and row,"short input")
            g=entry.strip()
            n,E,T=decode(g)
            if n==8:continue
            if n==9:
                h,A,_=json.loads(row)
            else:
                h,extra,A=json.loads(next(extras))
                require(not extra,"premature enlargement")
            require(h==g,"star order")
            options=[fork(E,T,a) for a in A]
            for k in range(3):
                for M in repeats(T,E,k):
                    if n==10:
                        require(choose(T,M,options),"missing order ten")
                        count[n,k,"local graphs"]+=len(terminal_graphs(k))
                        continue
                    direct={S for S,_ in options if all((x in S[0])!=(y in S[0]) for x,y in M)}
                    if len(direct)<1+(not k):
                        require(n==9 and k==2 and g=="H?opvbE" and T==tuple(range(6)),
                                "unexpected obstruction")
                        augmented.append((g,E,M))
                        count[n,k,"enlarge"]+=1
                    else:count[n,k,"direct"]+=1
    with open(long) as f:
        sizes=Counter()
        for entry,line in zip_longest(f,large):
            require(entry and line,"long certificate length")
            g=entry.strip()
            n,E,T=decode(g)
            sizes[n]+=1
            name,*parts=line.split()
            require(name==g and len(parts)%4==0,"long path input")
            offerings=[odd_path(T,E,parts[i:i+4]) for i in range(0,len(parts),4)]
            for k in range(14-n):
                for M in repeats(T,E,k):
                    if v['handle_available'](offerings,M,n):
                        count[n,k,"path"]+=1
                    else:
                        require(n==12 and k==1,"missing long offer")
                        separate(g,E,T,M,next(extras))
                        count[n,k,"two centres"]+=1
        require(sizes=={12:1615,13:15326},"long core counts")
    for g,E,M in augmented:enlarged(g,E,M,next(extras))
    require(next(extras,None) is None,"surplus star certificate")
    for (n,k,method),value in sorted(count.items()):
        print(n,k,method,value)


if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=="--control":
        with gzip.open(sys.argv[2],"rt") as large:
            g,*parts=next(large).split()
            n,E,T=decode(g)
            odd_path(T,E,parts[:4])
        sys.exit(0)
    with gzip.open(sys.argv[3],'rt') as proof,gzip.open(sys.argv[4],'rt') as large:
        verify(sys.argv[1],sys.argv[2],proof,large)
