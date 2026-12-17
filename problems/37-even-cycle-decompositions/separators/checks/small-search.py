"""Independent route enumeration on sides with three to seven or nine nonterminals."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
import sys


def graph(key):
    n=ord(key[0])-63
    digits=''.join(format(ord(c)-63,'06b') for c in key[1:])
    E=[(i,j) for j in range(n) for i in range(j) if digits[j*(j-1)//2+i]=='1']
    assert len(E)==2*n and all(sum(x in e for e in E)==4 for x in range(n))
    # Catalogue raw stream. Check all shores directly.
    tested=False
    for T in combinations(range(n),3):
        if not all(e in E for e in combinations(T,2)):
            continue
        A=[u for u in range(n) if u not in T]
        inner=[(A.index(i),A.index(j)) for i,j in E if i in A and j in A]
        pair=[tuple(k for k,u in enumerate(A) if tuple(sorted((x,u)))in E) for x in T]
        if n==12:
            if len(set(pair))!=3 or set(pair)&set(inner):
                continue
            if any(all(e in inner for e in combinations(S,2))
                   for S in combinations(range(9),3)):
                continue
        if not tested:
            tested=True
            if any(sum((x in U)!=(y in U) for x,y in E)<6
                   for r in range(2,n//2+1) for U in combinations(range(n),r)):
                return
        yield n-3,inner,pair


def routes(n, edges):
    a=[[] for _ in range(n+3)]
    for j,(u,v) in enumerate(edges):
        a[u].append((v,1<<j))
        a[v].append((u,1<<j))
    full=(1<<len(edges))-1
    def dfs(u,v,avoid,left,path):
        if u==v:
            yield path
            return
        for w,b in a[u]:
            if left&b and not (avoid>>w)&1:
                yield from dfs(w,v,avoid|(1<<w),left^b,path|b)

    @lru_cache(None)
    def cover(M):
        if not M:
            return [()]
        b=M&-M
        u,v=edges[b.bit_length()-1]
        return [(q|b,)+z for q in dfs(u,v,1<<u,M^b,0) for z in cover(M^b^q)]

    def direct(i,j,M):
        yield from dfs(n+i,n+j,1<<(n+i)|1<<(n+3-i-j),M,0)

    triples=[]
    for p in direct(1,2,full):
        for q in direct(0,2,full^p):
            for r in direct(0,1,full^p^q):
                for h in cover(full^p^q^r):
                    triples.append(((p,q,r),h))
    pairs=[[],[],[]]
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        edge=a[n+i][0][1]
        for p in direct(j,k,full):
            for q in dfs(n+j,n+k,1<<(n+j),full^p,0):
                for h in cover(full^p^q):
                    pairs[i].append((p,bool(q&edge),h))
    return cover(full),triples,pairs


def test(n,E,J):
    edges=E+[(n+i,j) for i,q in enumerate(J) for j in q]
    cycles,triples,pairs=routes(n,edges)
    comp=list(range(n+3))
    cot=[]
    for i,(u,v) in enumerate(edges):
        x,y=comp[u],comp[v]
        if x==y:
            cot.append(1<<i)
        else:
            comp=[x if z==y else z for z in comp]
    assert len(cot)==n+1 and len(set(comp))==1
    assignments=1<<len(cot)
    full=(1<<assignments)-1
    vec=[sum(1<<i for i in range(assignments) if i>>j&1) for j in range(len(cot))]

    @lru_cache(None)
    def value(m):
        r=0
        for e,b in zip(cot,vec):
            if m&e:
                r^=b
        return r

    def good(rest):
        w=full
        for c in rest:
            w&=~value(c)
        return w

    W=0
    for h in cycles:
        W|=good(h)
    A=[0]*8
    for paths,h in triples:
        x,y,z=map(value,paths)
        for r in range(8):
            A[r]|=good(h)&(x if r&1 else ~x)&(y if r&2 else ~y)&(z if r&4 else ~z)
    B=[[0,0]for _ in range(3)]
    C=[[0,0]for _ in range(3)]
    for i in range(3):
        for p,through,h in pairs[i]:
            w,u=good(h),value(p)
            for k in [0,1]:
                f=w&(u if k else ~u)
                B[i][k]|=f
                if not through:
                    C[i][k]|=f
    odd=value((1<<len(edges))-1)
    passed=0
    for r in range(8):
        ok=A[r]&(W|odd)
        for i in range(3):
            p=(r>>i)&1
            ok&=B[i][p]|(odd&C[i][1-p])
        passed|=ok
    universal=full^odd
    for r in [0,3,5,6]:
        universal&=A[r]
    for p,q in C:
        universal&=p&q
    if passed!=full:
        assert n==5 and (passed|universal)==full
        # A switching-equivalent weighting with unit interior and one
        # mixed pair has the same cycle sums as one of these three masks.
        for i in range(3):
            sig=(1<<len(E))-1 | 1<<(len(E)+2*i)
            gauge=[None]*(n+3)
            gauge[0]=0
            for _ in range(n+3):
                for k,(a,b) in enumerate(edges):
                    if (1<<k)not in cot:
                        if gauge[a]!=None:
                            gauge[b]=gauge[a]^((sig>>k)&1)
                        elif gauge[b]!=None:
                            gauge[a]=gauge[b]^((sig>>k)&1)
            assert None not in gauge
            for k,(a,b) in enumerate(edges):
                sig^=(gauge[a]^gauge[b])<<k
            idx=sum(1<<j for j,mask in enumerate(cot) if sig&mask)
            assert passed>>idx&1
    return assignments,assignments-passed.bit_count()


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('run without -O')
    count=Counter()
    for line in sys.stdin:
        k=line.strip()
        for n,E,J in graph(k):
            states,extra=test(n,E,J)
            count[n+3,'roots']+=1
            count[n+3,'states']+=states
            count[n+3,'extra']+=extra
    for n in [6,7,8,9,10,12]:
        print(n,count[n,'roots'],count[n,'states'],count[n,'extra'])
