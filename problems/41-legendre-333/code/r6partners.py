"""Solve the remaining projected partner test in the reflected order-six search.
All candidate triples are physical odd letters. The two linear systems are
formed directly from the cyclic length-37 vectors, over the field of three elements.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Use Python without optimization.")

E=Path(__file__).resolve().parents[1]/'evidence'
REP=[pow(2,i,37)for i in range(12)]
CL={pow(2,i,37):i%12 for i in range(36)}
ODD=(-3,-1,1,3)


def lag(x,s):
    return sum(a*b for a,b in zip(x,x[s:]+x[:s]))


def expand(v):
    return [v[-1]]+[v[CL[j]]for j in range(1,37)]


def compressed(x,d):
    return tuple(sum(x[i::d])for i in range(d))


def linear(M,sign):
    # Return solutions to the six skew or symmetric equations on a vector
    # with prescribed center and prescribed sum on its twelve orbits.
    def apply(u):
        v=expand(u)
        return [sum(x*(M[(i-d)%37]+sign*M[(i+d)%37]) for i,x in enumerate(v))%3
                for d in REP[:6]]+[sum(u[:-1])%3]
    b=[apply([int(j==i)for j in range(13)])for i in range(13)]
    def image(start,row):
        return tuple(sum(p*q for p,q in zip(r,row))%3 for r in zip(*b[start:start+6]))
    table=defaultdict(list);ix=[]
    for r in product(range(3),repeat=6):
        table[image(0,r)].append(r)
        ix.append((image(6,r),r))
    def solve(rhs,center):
        t=[(x-center*y)%3 for x,y in zip(rhs,b[12])]
        for a,right in ix:
            for left in table.get(tuple((x-y)%3 for x,y in zip(t,a)),()):
                yield left+right+(center%3,)
    return solve


def partner(A,M,S,c):
    assert len(A)==111 and len(M)==37 and M==expand([M[i] for i in REP]+[M[0]])
    assert sum(c)==M[0]and all((s-k)%3==0 for s,k in zip(S,c))
    def target(d):return -6-lag(A,(37+75*d)%111)
    skew=[target(d)-target(-d)for d in REP[:6]]
    sym=[-target(d)-target(-d)for d in REP[:6]]
    zsolve=linear(M,1)
    rsolve=linear(M,-1)
    cols=defaultdict(list)
    for p,m,l in product(ODD,repeat=3):
        cols[p+m+l,(m-l)%3,(-m-l)%3].append((p,m,l))
    stat=[0]*6
    for R in rsolve(skew+[(S[1]-S[2]-c[1]+c[2])//3],c[1]-c[2]):
        stat[0]+=1
        v=expand(R)
        want=[a+lag(v,d)for a,d in zip(sym,REP)]+[(S[0]-c[0]-1+M[0])//3]
        for Z in zsolve(want,c[0]-M[0]):
            stat[1]+=1
            lists=[cols[M[j],R[i],Z[i]]for i,j in enumerate(REP)]
            if not all(lists):continue
            stat[2]+=1
            for u in product(*lists):
                stat[3]+=1
                if any(3*sum(b[t]for b in u)+c[t]!=S[t] for t in (0,1)):continue
                stat[4]+=1
                B=[(c if i%37==0 else u[CL[i%37]])[i%3] for i in range(111)]
                assert compressed(B,37)==tuple(M) and compressed(B,3)==tuple(S)
                if all(lag(A,s)+lag(B,s)==668*(s==0)-6 for s in range(111)):
                    stat[5]+=1
                    yield B
    yield stat


def control():
    hits=json.loads((E/'blocks.json').read_text())
    A,B=next((a,b)for a,b in hits if sorted(compressed(a,3))==[-1,-1,3])
    c=tuple(B[37*i]for i in range(3))
    *v,s=partner(A,list(compressed(B,37)),compressed(B,3),c)
    assert B in v and s[-1]==len(v)
    return s
