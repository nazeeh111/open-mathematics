"""Enumerate frontier states after a tiled rectangle of given depth on one side of a full line."""
from collections import defaultdict,Counter
from itertools import product
from functools import lru_cache


def options(a,b,height):
    if height==0:
        yield ()
    for h,w in [(a,b),(b,a)]:
        if height>=h:
            for u in options(a,b,height-h):
                yield ((h,w),)+u


def advance(state,a,b,height):
    after=[]
    n=0
    for h,w,d in state:
        if d+1<w:
            after.append((h,w,d+1));n+=h
        else:
            after.append((h,w,None))
    def fill(k):
        if k==len(after):
            yield ()
            return
        if after[k][2]!=None:
            for rest in fill(k+1):yield (after[k],)+rest
            return
        end=k
        gap=0
        while end<len(after) and after[end][2]==None:
            gap+=after[end][0];end+=1
        for word in options(a,b,gap):
            for rest in fill(end):
                yield tuple((h,w,0) for h,w in word)+rest
    yield from fill(0)


def key(state,a):
    return tuple(tuple(d for h,w,d in state if (h==a)==g) for g in [True,False])


def signature(state,a):
    j=0;v=[]
    for h,w,d in state:
        if h==a:v.append(j)
        else:j+=1
    return tuple(v)


def interval(sigs,m):
    lo=tuple(map(min,zip(*sigs)))
    hi=tuple(map(max,zip(*sigs)))
    if lo not in sigs or hi not in sigs:return False,lo,hi
    @lru_cache(None)
    def count(i,v):
        if i==len(lo):return 1
        return sum(count(i+1,x) for x in range(max(v,lo[i]),hi[i]+1))
    return count(0,0)==len(sigs),lo,hi


def rectify(a,b,H,D):
    reached={tuple((h,w,0) for h,w in p) for p in options(a,b,H)}
    seen=set()
    for t in range(D+1):
        if not reached or frozenset(reached) in seen:return
        seen.add(frozenset(reached))
        classes=defaultdict(set)
        for v in reached:
            classes[key(v,a)].add(signature(v,a))
        for words,S in classes.items():
            if len(S)>1 and not interval(S,len(words[1]))[0]:
                print('COUNTEREXAMPLE',a,b,H,t,words,sorted(S),interval(S,len(words[1])),flush=True)
                return True
        reached=set(y for state in reached for y in advance(state,a,b,H))


if __name__=='__main__':
    for a,b in [(2,3),(2,5),(3,4),(3,5),(4,5)]:
        for H in range(2*a+b,4*a+3*b+2):
            if rectify(a,b,H,4*a*b):break
            print('rectangular',a,b,H,flush=True)
