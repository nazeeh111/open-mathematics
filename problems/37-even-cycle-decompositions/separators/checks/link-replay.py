"""Check six-terminal path lists and quantify over exterior identifications.

Input is the full selected core stream, in graph6, from the independent
labelled-mass verification. The routing finder is never imported.
"""
from itertools import combinations, permutations, product, zip_longest
from collections import Counter
from functools import cache
from pathlib import Path
import json
import sys


def require(p, why):
    if not p:
        raise ValueError(why)


def pair(x, y):
    return (x,y) if x < y else (y,x)


def decode(g):
    n = ord(g[0]) - 63
    require(8 <= n <= 13, 'core order')
    links = [(i,j) for j in range(n) for i in range(j)]
    word = 0
    for b in g[1:]:
        word = 64*word + ord(b)-63
    shift = 6*(len(g)-1)-len(links)
    require(0 <= shift < 6 and word%(1<<shift)==0, 'bad code')
    edges = {e for i,e in enumerate(reversed(links)) if (word>>(i+shift))&1}
    tips = tuple(x for x in range(n) if sum(x in e for e in edges)==3)
    require(len(tips)==6 and len(edges)==2*n-3, 'degrees')
    return n,edges,tips


def weight(w):
    return (len(w)-1) % 2


def route(P, expected):
    require(2<=len(P)==len(set(P)), 'non-simple path')
    require(set((P[0],P[-1]))==expected, 'endpoints')


def partition(E, paths, cycles):
    left = E.copy()
    for C in cycles:
        require(len(C)>=4 and len(C)==len(set(C)) and len(C)%2==0, 'cycle')
        for x,y in zip(C, C[1:]+C[:1]):
            left.remove(pair(x,y))
    for P in paths:
        for x,y in zip(P,P[1:]):
            left.remove(pair(x,y))
    require(not left, 'missing edge')


def fork(E,T,w):
    X,Y,a,b,rows = w
    require(sorted(X+Y)==list(T) and len(X)==len(Y)==3,'triple split')
    require(len(a)==len(b)==3 and set(a+b)<={0,1},'arm weights')
    require(sum(a)%2==sum(b)%2==0,'normalization')
    require(len(rows)==9,'9 entries')
    t=dict(zip(X+Y,a+b))
    for k,(p,q,w,C) in enumerate(rows):
        x,y=X[k//3],Y[k%3]
        route(p,set(X)-{x})
        route(q,set(Y)-{y})
        route(w,{x,y})
        require(not set(p).intersection(q),'repeated vertex on a double visit')
        require((weight(p),weight(q),weight(w))==(t[x],t[y],1^t[x]^t[y]),'lifted weights')
        partition(E,[p,q,w],C)
    return tuple(sorted((tuple(sorted(X)),tuple(sorted(Y))))), t


def handle(E,T,rec):
    p,L,b,rows=rec
    ends={p[0],p[-1]}
    route(p,ends)
    require(set(L)==set(T)-ends and len(ends)==2 and len(L)==4,'handle assignment')
    require(weight(p)==1 and len(b)==4 and set(b)<={0,1} and sum(b)%2==0,'handle signs')
    val=dict(zip(L,b))
    require(len(rows)==3,'three pairings')
    for i,(q,r,C) in enumerate(rows):
        route(q,{L[0],L[i+1]})
        route(r,set(L)-{L[0],L[i+1]})
        require(not set(p).intersection(q+r),'handle collision')
        for w in [q,r]:
            require(weight(w)==val[w[0]]^val[w[-1]],'pair sum')
        partition(E,[p,q,r],C)
    return ends,val


@cache
def terminal_graphs(k):
    """First k of the 6-k vertices have two ports. Test every subset."""
    N = 6-k
    pairs = list(combinations(range(N),2))
    result = []
    for mask in range(1<<len(pairs)):
        if mask.bit_count()>6-2*k:
            continue
        F = {e for i,e in enumerate(pairs) if mask>>i&1}
        if any(sum(x in e for e in F)>2+(x>=k) for x in range(N)):
            continue
        if any({(i,j),(j,l),(i,l)}<=F for i,j,l in combinations(range(N),3)):
            continue
        if any(sum(i in A and j in A for i,j in F)>sum(i>=k for i in A)
               for j in range(2,N+1) for A in combinations(range(N),j)):
            continue
        result.append(F)
    return result


def repeats(T,E,k):
    if not k:
        yield ()
        return
    for M in combinations([p for p in combinations(T,2) if p not in E],k):
        if len(set(sum(M,())))==2*k:
            yield M


def handle_available(options,M,s):
    for e,b in options:
        if any(e==set(q) for q in M):
            continue
        if not all(b[u]==b[v] for u,v in M if u in b and v in b):
            continue
        if s==9:
            # Leave one double contact. The handle uses one ordinary
            # port and one port at the other double contact.
            if len(M)!=2 or len(set(sum(M,())) & e)!=1:
                continue
        return True
    return False


def choice8(stars,M,graph,T):
    # An identification of the labels onto exactly 6-k neighbours.
    P=list(M)+[(x,) for x in T if x not in sum(M,())]
    op={v:i for i,B in enumerate(P) for v in B}
    usable=set()
    folded={}
    for (X,Y),a in stars:
        own={v:0 if v in X else 1 for v in T}
        shared=[(i,j) for i,j in M if own[i]==own[j]]
        if len(shared)==1:
            x,y=shared[0]
            # Require equal bits and absence of a new double edge after contraction.
            third=next(w for w in T if own[w]==own[x] and w!=x and w!=y)
            if a[x]!=a[y] or pair(op[x],op[third]) in graph:
                continue
            if len(M)==2 or any(op[x] in e for e in graph):
                return 'fold with repetition'
            folded.setdefault(pair(x,y),set()).add(third)
            continue
        if shared or not any(a.values()):
            continue
        # Test the actual labelled graph after putting in two centres.
        h={e:1 for e in graph}
        h[6,7]=1
        for v in T:
            h[op[v],6+own[v]]=1-a[v]
        tri=[]
        for i,j,l in combinations(range(8),3):
            F={(i,j),(j,l),(i,l)}
            if F<=h.keys() and sum(h[e] for e in F)%2:
                tri.append(F)
        if len(tri)>2 or (len(tri)==2 and tri[0].isdisjoint(tri[1])):
            continue
        if M:
            return 'separated repetition'
        if sum(own[P[x][0]]!=own[P[y][0]] for x,y in graph)>=4:
            return 'four crossings'
        usable.add((X,Y))
    if any(len(b)>=2 for b in folded.values()):
        return 'two folds'
    if len(usable)>=2:
        return 'two splits'
    raise ValueError(('uncovered',M,graph,T,usable,folded))


def main():
    with open(sys.argv[1],encoding='ascii') as f, open(sys.argv[2],encoding='ascii') as cert:
        count=Counter()
        choices=Counter()
        for g,line in zip_longest(f,cert):
            require(g and line, 'length')
            n,E,T=decode(g.strip())
            key,A,B=json.loads(line)
            require(key==g.strip(),'catalogue drift')
            stars=[fork(E,T,w) for w in A]
            arms=[handle(E,T,w) for w in B]
            count[n]+=1
            for k in range(0,min(2,11-n)+1):
                for M in repeats(T,E,k):
                    if n==8:
                        for L in terminal_graphs(k):
                            choices[n,choice8(stars,M,L,T)]+=1
                    elif n==9:
                        candidates={S for S,b in stars if all((x in S[0])!=(y in S[0]) for x,y in M)}
                        if len(candidates)>=1+(k==0):
                            choices[n,'two centres']+=1
                        else:
                            require(handle_available(arms,M,n),'order 9 fallback')
                            choices[n,'path']+=1
                    else:
                        require(handle_available(arms,M,n),'no handle')
                        choices[n,'path']+=1
        require(count=={8:2,9:5,10:32,11:184},'order coverage')
        for key,value in sorted(choices.items()):
            print(*key,value)
        print('verified',dict(sorted(count.items())))


if __name__=='__main__':
    main()
