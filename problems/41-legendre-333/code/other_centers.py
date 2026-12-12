"""Check extension of all literal-10 profiles with other central sums.

Verify every projected lag before using the witnesses. The first lifting
count uses multiplication of the column polynomials and the second uses
multinomial coefficients with an explicit search for the t permutation.
"""
from collections import Counter
from itertools import permutations
from math import prod
from pathlib import Path
import json

from centers import C,read,triples
from fibers import ways,stabilizer
from lift import check,project,demand
from normalized9 import blockways,power,switching

E=Path(__file__).resolve().parents[1]/'evidence'


def pattern(pair):
    return tuple(tuple(sorted(zip(project(x,3),x[::37]))) for x in pair)


def size(x,r,c):
    order=next(v for v in permutations(range(3)) if
       [(project(r,3)[i],r[37*i]) for i in v]==list(zip(project(x,3),project(c,3))))
    results=[]
    for t,b in enumerate(order):
        row=[r[(37*b+75*pow(2,j,37))%111] for j in range(12)]
        targets=[(v-d)//3 for v,d in zip(x[t::3],c[t::3])]
        demand(sum(row)==sum(targets))
        results.append(ways(row,targets))
    return results


def verify():
    pool={}
    for a,b in json.loads((E/'other-centers.json').read_text()):
        check(a,b)
        check(project(a,37),project(b,37))
        for r in (a,b):
            demand(stabilizer(r)==(1,10,100))
            demand(all(r[i]==r[10*i%111] for i in range(111)))
        tag=pattern((a,b))
        demand(tag not in pool and power(a)<power(b))
        pool[tag]=(a,b)
    demand(len(pool)==9)
    used=Counter()
    for h in (1,2):
        bounds=[]
        for x,y in read(h):
            key=triples((x,y))
            used[key]+=1
            a,b=pool[key]
            c,d=C[h]
            if power(x)>334:x,y,c,d=y,x,d,c
            na=blockways(x,a,c)
            nb=blockways(y,b,d)
            demand((na,nb)==(size(x,a,c),size(y,b,d)))
            n=switching(na+nb)
            # Select the two largest block counts in the switched row.
            candidates=[]
            for v,w in ((na,nb),(nb,na)):
                i,j,k=sorted(v)
                candidates.append(i*max(0,j-9)*max(0,k-9)*prod(w)//4)
            demand(max(candidates)==n and n>=2**60)
            bounds.append(n)
        print(*map(sum,C[h]),len(bounds),min(bounds))
    demand(set(pool)==set(used))
    for k in sorted(used):
        print(k,used[k])


if __name__=='__main__':
    verify()
