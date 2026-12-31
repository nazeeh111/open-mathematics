#!/usr/bin/env python3
"""Exact finite checks for the interval construction, on the two raw rows."""
from collections import deque
import json
from math import isqrt


def params(n):
    assert n>=257
    p=isqrt((n-1)//64)
    m=4*p*p
    B=4*m-4*p
    D=2*B+p
    L=n-2*D
    assert p>=2 and 1<=L and n<=64*m and n**3<=1024**2*(p*m)**2
    return p,m,B,D,L


def table(p,L):
    m=4*p*p
    B=4*m-4*p
    D=2*B+p
    M=B-m
    # Incremental generation of the tape. No calls to the closed-form map.
    tape=[]
    y=0
    for i in range(D):
        if B<=i<B+p:
            tape.append(0)
            continue
        x=i if i<B else i-p
        tape.append(L+D+y%m)
        y+=1+int(M<=x<M+2*m and (x+1-M)%p==0)
    assert y==8*m
    a=list(range(1,L+1))+[L+D if B+p<=u+m and u<=B else 0 for u in range(D)]+tape
    b=list(range(L))+[L+(u+1)%D for u in range(D)]+[L+D+(u+1)%D for u in range(D)]
    assert len(a)==len(b)==L+2*D and set(a)==set(range(L+1))|set(range(L+D,L+D+m))
    assert sorted(b)==list(range(len(a)))
    return (a,b),m,B,D


def structural(rows,L,m,B,D):
    a,b=rows
    n=len(a)
    rev=[[] for _ in a]
    for t in rows:
        for i,y in enumerate(t):
            rev[y].append(i)
    for graph in [list(zip(a,b)),rev]:
        seen={0}
        todo=deque([0])
        while todo:
            for x in graph[todo.popleft()]:
                if x not in seen:
                    todo.append(x)
                    seen.add(x)
        assert len(seen)==n
    # Check an actual reset from all states. Runs of clocks are evaluated
    # using their exact permutation cycles. The first gate uses the raw row.
    def clock(x,u):
        if x<L: return x
        base=L if x<L+D else L+D
        return base+(x-base+u)%D
    assert all(clock(x,1)==b[x] for x in range(n))
    live=set(a)
    length=1
    def block(u):
        nonlocal live,length
        live={a[clock(x,u)] for x in live}
        length+=u+1
    steps=0
    while any(x>L for x in live):
        old=sum(x>L for x in live)
        i=next(x-L-D for x in live if x>L)
        block((-i)%m)
        block(B+1)
        assert sum(x>L for x in live)<old
        steps+=1
    for j in range(L):
        block(B)
        block(B+1)
        for _ in range(L):
            block(0)
        assert min(live)>=j+1
    assert live=={L}
    return steps,length


def runlen(mask,m):
    # Find the longest cyclic string of set bits.
    if mask==(1<<m)-1:
        return m
    x=mask|(mask<<m)
    count=0
    while x:
        count+=1
        x&=x>>1
    return count


def windows(rows,L,m,B,D,p):
    a,b=rows
    base=L+D
    full=(1<<m)-1
    live=list(range(base,base+m))
    g=L
    classes=dict(early=0,ordinary=0,partial=0,active=0)
    tests=0
    for u in range(D):
        holes=sum(a[x]==0 for x in live)
        active=a[g]==base
        assert active==(holes==p)
        assert a[g] in (0,base)
        cat='active' if active else 'partial' if holes else 'early' if u<B-2*m else 'ordinary'
        classes[cat]+=1
        if active:
            assert runlen(sum(1<<i for i,x in enumerate(live) if a[x]==0),m)>=p
        pre=[0]*m
        for i,x in enumerate(live):
            if a[x]:
                pre[a[x]-base]|=1<<i
            if u<B-2*m:
                assert a[x]==base+(u+i)%m
        for z in range(m):
            # Test output width d+1 for every d in the interval lemma.
            mask=pre[z]
            guarded=active and z==0
            for h in range(2,p+2):
                y=(z+h-1)%m
                mask|=pre[y]
                guarded |= active and y==0
                if not guarded:
                    assert runlen(mask,m)>=h-(u>=B-2*m),(p,u,z,h,mask)
                tests+=1
        live=[b[x] for x in live]
        g=b[g]
    assert g==L and live==list(range(base,base+m))
    assert sum(classes.values())==D
    assert tests==D*m*p
    return classes,tests


def witness(rows,L,m,D,p):
    a,b=rows
    base=L+D
    R=set(range(len(a)))
    runs=[0]+[2*m]*p+[3*m-p]
    for u in runs:
        for _ in range(u):
            R={b[x] for x in R}
        R={a[x] for x in R}
    assert 0 not in R and sum(u+1 for u in runs)==2*p*m+3*m+2
    # Check the actual preimages of all suffixes on the gate image.
    start=m-3*p
    now={0}
    counts=[]
    for j,u in enumerate(reversed(runs[1:])):
        def through(x):
            if x<L:
                return a[x]
            lo=base if x>=base else L
            return a[lo+(x-lo+u)%D]
        now={x for x in set(a) if through(x) in now}
        assert now==set(range(base+start,base+start+p-j))
        counts.append(len(now))
    assert not now
    return dict(upper=sum(u+1 for u in runs),counts=counts,last_size=len(R))


def exact(rows,L,m,B,D):
    # Work on the image immediately after a gate. The first clock run
    # permutes the full state set. Later clock exponents reduce modulo D.
    # The shortest avoiding word ends at the gate that loses chain state 0.
    from heapq import heappush,heappop
    a,b=rows
    base=L+D
    full=(1<<m)-1
    inputs=list(range(base,base+m))
    g=L
    choices={}
    for u in range(D):
        outcome=tuple(a[x]-base if a[x] else -1 for x in inputs)
        key=(a[g]==base,outcome)
        choices.setdefault(key,u)
        inputs=[b[x] for x in inputs]
        g=b[g]
    dist={full:1}
    todo=[(1,full)]
    back={}
    goal=-1
    while todo:
        d,S=heappop(todo)
        if dist[S]!=d:
            continue
        if S==goal:
            runs=[]
            while S!=full:
                S,u=back[S]
                runs.append(u)
            runs=[0]+runs[::-1]
            R=set(range(len(a)))
            for u in runs:
                for _ in range(u):
                    R={b[x] for x in R}
                R={a[x] for x in R}
            assert 0 not in R and sum(x+1 for x in runs)==d
            return dict(optimum=d,runs=runs,examined=len(dist))
        for (active,pattern),u in choices.items():
            T=int(active)
            served=not active
            x=S
            while x:
                bit=x&-x
                y=pattern[bit.bit_length()-1]
                if y==-1:
                    served=True
                else:
                    T|=1<<y
                x-=bit
            if not served:
                T=goal
            nd=d+u+1
            if nd<dist.get(T,float('inf')):
                dist[T]=nd
                back[T]=(S,u)
                heappush(todo,(nd,T))
    raise AssertionError("no omission")


def main():
    for n in range(257,100001):
        params(n)
    tests=[]
    for p in range(2,7):
        for L in (1,2,9):
            rows,m,B,D=table(p,L)
            steps,d=structural(rows,L,m,B,D)
            rec=dict(p=p,L=L,n=len(rows[0]),orbit=m,clock_period=D,lower=p*(B-2*m),
                     proof_word=witness(rows,L,m,D,p),reset_length=d,passes=steps)
            if L==1:
                rec['windows'],rec['intervals']=windows(rows,L,m,B,D,p)
                if p==2:
                    rec['exact']=exact(rows,L,m,B,D)
            tests.append(rec)
    return dict(instances=tests,order_checks=100000-256)


if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),sort_keys=True,indent=2))
