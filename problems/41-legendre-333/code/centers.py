"""All central sum patterns for the literal multiplier 10.

This calculation at length 9 does not impose the character margins.
Normalize by the central signs on j=0, including their sums as data.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from normalized9 import CENTRAL, action, corr9, power, words
from lift import demand, project

E=Path(__file__).resolve().parents[1]/'evidence'
NAMES=('normalized9','seven9','minus9')
def signs(code):
    return tuple(2*int(i)-1 for i in code)
C=(CENTRAL,(signs('011111111'),)*2,(signs('000001001'),signs('001011011')))


def sym(p,g):
    t,u,r,s,e,f=g
    return action(p[t],u,r,e),action(p[1-t],u,s,f)


def centers():
    rows=[x for x in product((1,-1),repeat=9) if sum(x)%6==1]
    codes={x:tuple(corr9(x,j)%3 for j in range(1,5)) for x in rows}
    allowed={(x,y) for x,y in product(rows,repeat=2) if all(
        (p+q+2)%3==0 for p,q in zip(codes[x],codes[y]))}
    h=[]
    for c in C:
        reps=set()
        fixes=[]
        for g in product((0,1),(1,2,4),range(9),range(9),(1,-1),(1,-1)):
            v=sym(c,g)
            if c==v:fixes.append(g)
            reps.add(v)
        demand(len(fixes)*len(reps)==1944 and reps<=allowed)
        allowed-=reps
        h.append(fixes)
    demand(not allowed)
    return h


def key(x):
    return tuple(sorted(zip(project(x,3),project([1 if v%6==1 else -1 for v in x],3))))


def triples(p):
    x,y=p
    return (key(x),key(y)) if power(x)<334 else (key(y),key(x))


def read(i):
    return [words(line) for line in (E/(NAMES[i]+'.txt')).read_text().splitlines()]


def verify():
    for i,fixes in enumerate(centers()):
        rows=read(i)
        population=set(rows)
        demand(len(rows)==len(population)==(1756,1008,924)[i])
        leaders=Counter()
        for p in rows:
            x,y=p
            demand(sum(x)==sum(y)==1 and all(abs(v)<=21 for v in x+y))
            demand(all((v-c)%6==0 for v,c in zip(x+y,C[i][0]+C[i][1])))
            demand([corr9(x,s)+corr9(y,s) for s in range(5)]==[594,-74,-74,-74,-74])
            images={sym(p,g) for g in fixes}
            demand(images<=population and len({triples(w) for w in images})==1)
            if p==min(images):
                leaders[triples(p)]+=1
        print(*map(sum,C[i]),1944//len(fixes),len(fixes),len(rows),sum(leaders.values()))
        for rule,m in sorted(leaders.items()):
            print(' ',rule,m)


def replay(cache):
    for i in (1,2):
        name=NAMES[i]
        cache.job(name,[cache.compile('normalized9'),i],out=(E/(name+'.txt')).read_bytes())


if __name__=='__main__':
    verify()
