"""Enumerate all permissible length-nine profiles for the two order-three
graph actions, then validate witnesses and independent rotations of their blocks.
"""
from collections import Counter
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

from check_pair import check as full_check
from check_partial import check as partial_check
from lift import check, project, demand
from fibers import stabilizer


def canonical(x):
    return min(tuple(x[(r+i*d)%9] for i in range(9)) for r in range(9) for d in (-1,1))


def power(x):
    return (3*sum(i*i for i in project(x,3))-1)//2


def census():
    # A physical graph-invariant word has repeated rows at t=1,2. At each of
    # r=0,3,6 there are twelve triples and one singleton, giving +/-1 mod 6.
    # Use independent reversals to put the two repeated entries in order.
    by_energy={}
    odds = range(-21,22,2)
    for d,e in product(range(-7,8,2),repeat=2):
        if d>e:
            continue
        for a,b in product(odds,repeat=2):
            c=1-a-b-3*(d+e)
            if abs(c)>21 or a*b*c%3==0:
                continue
            x=(a,d,e,b,d,e,c,d,e)
            n=sum(j*j for j in x)
            if n<=585 and power(x)<668:
                by_energy.setdefault(n,set()).add(canonical(x))
    pairs=set()
    for n,L in by_energy.items():
        for a in L:
            p=power(a)
            if p>334:
                continue
            for b in by_energy.get(594-n,()):
                if power(b)+p==668:
                    # Equal powers would require an odd triple of square sum 223.
                    demand(p<334)
                    check(a,b)
                    pairs.add((a,b))
    demand(Counter(power(x) for x,y in pairs)=={64:7,172:12}, "graph census")
    return pairs


def rotate(x,a,b):
    # A shift of 111 preserves j mod 37 and increments r mod 9 by 3.
    return [x[(i+111*(0,a,b)[i%3])%333] for i in range(333)]


def defects(row1,row2):
    # A third, bit-parallel check of autocorrelation on sign words.
    m=(1<<333)-1
    masks=[sum((a<0)<<i for i,a in enumerate(x)) for x in (row1,row2)]
    return [s for s in range(1,167) if
            sum((v & ((v>>s)|((v<<(333-s))&m))).bit_count() for v in masks)!=165]


def verify(data,rotations=True):
    required=census()
    labels={(h,k) for k in required for h in (121,211)}
    total=0
    for h,rows in data:
        z=partial_check(rows)
        q=full_check(rows)
        group=[1,10,100]
        actual=sorted([1,h,h*h%333])
        demand(not q['accepted'] and q['correlations']==z['correlations'],"lag mismatch")
        demand(z['groups']==[actual,actual], "unexpected multiplier group")
        key=tuple(canonical(project(x,9)) for x in rows)
        demand((h,key) in labels, "repeated or incorrect profile")
        labels.remove((h,key))
        for n in (9,37,111):
            check(*(project(x,n) for x in rows))
        qr={pow(u,2,37) for u in range(1,37)}
        for t,x in enumerate(rows):
            demand(all(x[i]==x[h*i%333] for i in range(333)))
            v=[1]+[(3 if j in qr else -3)*(-1 if t else 1) for j in range(1,37)]
            demand(project(x,37)==v, "quadratic-character marginal")
            demand(stabilizer(project(x,111))==tuple(group), "projected multiplier group")
        if not rotations:
            continue
        images=[[rotate(x,i,j) for i,j in product(range(3),repeat=2)] for x in rows]
        for x,words in zip(rows,images):
            demand(len(set(map(tuple,words)))==9)
            for word in words:
                demand(all(project(word,n)==project(x,n) for n in (9,111)))
                demand(all(word[i]==word[h*i%333] for i in range(333)))
        for a,b in product(*images):
            failures=defects(a,b)
            demand(failures and all(gcd(s,333)==1 for s in failures),
                   "rotated example requires inspection")
            total+=1
    demand(not labels,"missing graph examples")
    print("graph profiles",len(required),"witnesses",len(data),"oriented sign pairs checked",total)


if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'evidence'/'graphs.json'
    verify(json.loads(path.read_text()))
