#!/usr/bin/env python3
"""Translate finite alphabets to binary and check the guard and distance."""
from collections import deque
from itertools import product
from random import Random
import json


def act(rows, S, word):
    for i in word:
        S = {rows[i][s] for s in S}
    return S


def shortest(rows,q):
    n = len(rows[0])
    pre = [[0]*n for _ in rows]
    for j,row in enumerate(rows):
        assert len(row)==n
        for x,y in enumerate(row):
            assert 0<=y<n
            pre[j][y] |= 1<<x
    start = 1<<q
    queue = deque([start])
    found = {start:()}
    while queue:
        S = queue.popleft()
        for i,col in enumerate(pre):
            t,y = S,0
            while t:
                h=t&-t
                t-=h
                y|=col[h.bit_length()-1]
            if y not in found:
                found[y]=(i,)+found[S]
                if not y:
                    assert q not in act(rows,set(range(n)),found[y])
                    return found[y]
                queue.append(y)
    return None


def connected(rows):
    n=len(rows[0])
    def bfs(reverse):
        seen={0}
        while True:
            size=len(seen)
            for row in rows:
                if reverse:
                    seen.update([i for i,x in enumerate(row) if x in seen])
                else:
                    seen.update([row[i] for i in seen])
            if size==len(seen):
                return size==n
    return bfs(False) and bfs(True)


def reset(rows,q):
    n=len(rows[0])
    queue=deque([frozenset(range(n))])
    words={queue[0]:()}
    while queue:
        X=queue.popleft()
        if len(X)==1 and q not in X:
            return words[X]
        for i,row in enumerate(rows):
            Y=frozenset(row[x] for x in X)
            if Y not in words:
                words[Y]=words[X]+(i,)
                queue.append(Y)
    return None


def trie(rows,q):
    m,k=len(rows[0]),len(rows)
    d=max(1,(k-1).bit_length())
    def code(i):
        return tuple((i>>j)&1 for j in reversed(range(d)))
    # Star is 0. Nodes store just nontrivial code prefixes, or None for a miss.
    nodes=[None]
    roots=[(x,()) for x in range(m)]
    nodes+=roots
    nodes+=[(x,None) for x in range(m)]
    output={}
    for x in range(m):
        seen=set()
        for i,row in enumerate(rows):
            if row[x]!=x:
                u=code(i)
                output[x,u]=row[x]
                for j in range(1,d+1):
                    seen.add(u[:j])
        nodes.extend((x,u) for u in sorted(seen))
    index={p:i for i,p in enumerate(nodes)}
    edits=sum(x!=y for a in rows for x,y in enumerate(a))
    assert len(nodes)<=1+2*m+d*edits
    a=[[0],[0],[1+q]]
    for x,u in nodes[1:]:
        for b in range(2):
            a[b].append(index.get((x,None if u is None else u+(b,)),index[x,None]))
        y=output.get((x,u),x)
        a[2].append(0 if y==q else 1+y)
    def read(v):
        answer=[]
        j=0
        for i,b in enumerate(v):
            if b==2:
                if i-j==d:
                    t=sum(v[j+l]<<(d-1-l) for l in range(d))
                    if t<k:
                        answer.append(t)
                j=i+1
        assert len(v)>=(d+1)*len(answer)
        return tuple(answer)
    return a,lambda i:code(i)+(2,2),read,2,d+1


def unary(rows,q):
    n,k=len(rows[0]),len(rows)
    a=[[0],[1+q]]
    for i in range(k+1):
        for x in range(n):
            a[0].append(1+((i+1)%(k+1))*n+x)
            y=rows[i-1][x] if i else x
            a[1].append(0 if y==q else 1+y)
    def read(v):
        answer=[]
        i=0
        for b in v:
            if b:
                if i:
                    answer.append(i-1)
                i=0
            else:
                i=(i+1)%(k+1)
        assert len(v)>=2*len(answer)
        return tuple(answer)
    return a,lambda i:(0,)*(i+1)+(1,1),read,1,2


def verify_stage(rows,q,resetword,short,rule):
    a,code,read,fire,price=rule(rows,q)
    n,m=len(rows[0]),len(a[0])
    assert connected(a)
    for i,row in enumerate(rows):
        for x,y in enumerate(row):
            assert act(a,{1+x},code(i))=={1+y}
        assert act(a,{0},code(i))=={0}
    w=sum((code(i) for i in resetword),())
    assert act(a,set(range(1,n+1)),w)=={1+next(iter(act(rows,set(range(n)),resetword)))}
    v=(fire,)+w+(fire,)+w
    assert len(act(a,set(range(m)),v))==1 and 0 not in act(a,set(range(m)),v)
    opt=shortest(a,0)
    assert opt is not None and len(opt)>=price*len(short)
    decoded=read(opt)
    assert q not in act(rows,set(range(n)),decoded)
    return a,v,opt


def check(rows,q,rst):
    word=shortest(rows,q)
    assert word
    t,r1,s1=verify_stage(rows,q,rst,word,trie)
    b,r2,s2=verify_stage(t,0,r1,s1,unary)
    return [len(rows[0]),len(rows),len(word),len(t[0]),len(s1),len(b[0]),len(s2)]


def main():
    total=0
    champions={}
    def sample(rows):
        nonlocal total
        if not connected(rows):
            return
        for q in range(len(rows[0])):
            rst=reset(rows,q)
            if rst is None:
                continue
            lengths=check(rows,q,rst)
            total+=1
            key=str(len(rows))
            if key not in champions or lengths[6]>champions[key]['sizes']:
                champions[key]=dict(rows=rows,q=q,trace=lengths,sizes=lengths[6])
    for k in range(2,5):
        for rows in product(list(product(range(2),repeat=2)),repeat=k):
            sample(rows)
    rng=Random(1709)
    for n in (3,4,5):
        for k in (2,3,4,6):
            for _ in range(6):
                sample([tuple(rng.randrange(n) for x in range(n)) for i in range(k)])
    sample([(1,0,3,2,0,5,5),(0,2,1,4,5,6,3)])
    return dict(total=total,champions=champions)


if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),indent=2,sort_keys=True))
