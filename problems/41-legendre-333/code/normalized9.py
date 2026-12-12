"""Count order-three lifts, including a non-character choice at P = 256.

The order of the two margins at 37 can be restored after any exchange
using a simultaneous nonsquare decimation fixing the length-9 index.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations,product
from math import prod
from pathlib import Path
import json

from fibers import stabilizer
from lift import check,project,demand,orient
from graphs import power

E=Path(__file__).resolve().parents[1]/'evidence'
CENTRAL=((1,1,1,-1,-1,1,-1,1,-1),(1,1,1,1,-1,-1,1,-1,-1))

def action(x,u,r,sign):
    return tuple(x[(u*i*sign+r)%9] for i in range(9))


def corr9(a,k):
    return sum(x*a[(i+k)%9] for i,x in enumerate(a))


def centers():
    words=[tuple(1 if i in p else -1 for i in range(9)) for p in combinations(range(9),5)]
    rows={v:tuple(corr9(v,k) for k in range(1,5)) for v in words}
    allowed={(a,b) for a,b in product(words,repeat=2)
             if all((x+y+2)%3==0 for x,y in zip(rows[a],rows[b]))}
    demand(len(allowed)==972,"central sign candidates")
    fixes=[]
    orbit=set()
    for swap,u,r,s,e,f in product((0,1),(1,2,4),range(9),range(9),(1,-1),(1,-1)):
        z=action(CENTRAL[swap],u,r,e),action(CENTRAL[1-swap],u,s,f)
        orbit.add(z)
        if z==CENTRAL:fixes.append((swap,u,r,s,e,f))
    demand(allowed==orbit and len(fixes)==2)
    demand(all(corr9(CENTRAL[0],i)+corr9(CENTRAL[1],i)==-2 for i in range(1,9)))
    return fixes


def words(line):
    a=tuple(map(int,line.split()))
    demand(len(a)==18)
    return a[:9],a[9:]


def normalized(pair):
    x,y=pair
    demand([sum(x),sum(y)]==[1,1] and all(-21<=i<=21 and i%2 for i in x+y))
    demand(all((a-b)%6==0 for t in range(2) for a,b in zip(pair[t],CENTRAL[t])))
    demand([corr9(x,i)+corr9(y,i) for i in range(5)]==[594,-74,-74,-74,-74])
    return pair


@cache
def counts(row):
    # Multiply the 12 choices of three signs, one column per H3 orbit.
    d={(0,0):1}
    for w in row:
        e=defaultdict(int)
        for p,q,r in product((-1,1),repeat=3):
            if p+q+r==w:
                for (i,j),n in d.items():e[i+p,j+q]+=n
        d=e
    demand(sum(d.values())==3**sum(abs(i)==1 for i in row))
    return d


def blockways(x,r,c):
    totals=project(x,3)
    aligned=orient(r,totals)
    # At power 64 equal totals can have different central entries. Choose
    # the affine ordering of the three classes by both pieces of data.
    if aligned[::37]!=project(c,3):
        for s,h in product((1,-1),(0,37,74)):
            z=[r[(s*i+h)%111] for i in range(111)]
            if project(z,3)==totals and z[::37]==project(c,3):
                aligned=z
                break
    demand(tuple(aligned[::37])==tuple(project(c,3)), "central columns")
    answer=[]
    for t in range(3):
        row=tuple(sorted(aligned[(37*t+75*pow(2,i,37))%111] for i in range(12)))
        v=[(x[j]-c[j])//3 for j in (t,t+3,t+6)]
        demand(sum(v)==sum(row))
        answer.append(counts(row).get((v[0],v[1]),0))
    return answer


def switching(z):
    def take(i,j):
        n=prod(max(0,a-9) if k in (i,j) else a for k,a in enumerate(z))
        return n//4
    return max(take(i,j) for h in (0,3) for i,j in combinations(range(h,h+3),2))


def extra(r):
    # An additional involution must pair the mixed noncentral H3 orbits.
    # The three central signs in each block are already fixed by the 9-word.
    if stabilizer(r)==(1,10,100):return 0
    demand(stabilizer(r)==(1,10,64,73,85,100))
    m=sum(abs(x)==1 for i,x in enumerate(r) if i%37)
    demand(m%6==0)
    return 3**(m//6)


def verify():
    fixes=centers()
    choices={}
    for a,b in json.loads((E/'blocks.json').read_text()):
        check(a,b)
        choices[tuple(sorted(project(a,3))),tuple(sorted(project(b,3)))]=(a,b,extra(a),extra(b))
    L=[normalized(words(line)) for line in (E/'normalized9.txt').read_text().splitlines()]
    S=set(L)
    demand(len(L)==len(S)==1756)
    groups=defaultdict(set)
    pop=defaultdict(int)
    bounds={}
    for p in L:
        z=[(action(p[t],u,r,e),action(p[1-t],u,s,f)) for t,u,r,s,e,f in fixes]
        demand(set(z)<=S,"central stabilizer")
        x,y=p
        c,d=CENTRAL
        if power(x)>334:x,y,c,d=y,x,d,c
        P=power(x)
        key=tuple(sorted(project(x,3))),tuple(sorted(project(y,3)))
        pop[P]+=1
        groups[P].add(min(z))
        a,b,ua,ub=choices[key]
        v=blockways(x,a,c)+blockways(y,b,d)
        n=switching(v)-ua*prod(v[3:])-ub*prod(v[:3])
        demand(n>0,"positive bound")
        if P not in bounds or n<bounds[P]:bounds[P]=n
    for P in sorted(pop):
        print(P,pop[P],len(groups[P]),bounds.get(P,0).bit_length()-1,bounds.get(P,0))
    demand(sum(map(len,groups.values()))==880 and len(groups[256])==98)
    demand(sum(pop.values())-pop[256]==1560 and min(bounds.values())==293827156877520000)
    demand(bounds[256]>=2**58)
    return bounds

if __name__=='__main__':
    verify()
