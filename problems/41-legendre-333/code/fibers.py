"""Lower bounds for lifts with prescribed 9 and 111 projections.

Minimize over a superset of legal triples. Every count is an integer. Each
input consists of two length-111 projected words, in ordinary cyclic order.
"""
from itertools import product
from math import comb, gcd
import json
from pathlib import Path
from lift import check, demand, project


def ways(row, triple):
    p, q = row.count(1), row.count(-1)
    h = row.count(3) - row.count(-3)
    diff = [(a-h-p+q)//2 for a in triple]
    demand(all((a-h-p+q)%2 == 0 for a in triple))
    # Split p exceptional minus signs. The q exceptional plus counts follow.
    count=0
    for i in range(p+1):
        for j in range(p-i+1):
            u,v,w=i+diff[0],j+diff[1],p-i-j+diff[2]
            if min(u,v,w) < 0:
                continue
            demand(u+v+w==q)
            count+=comb(p,i)*comb(p-i,j)*comb(q,u)*comb(q-u,v)
    return count


def minima(row, switching):
    # An ordered triple in one sign row, with the same residue modulo 3.
    s=sum(row)
    out={}
    for a,b in product(range(-21,22,2),repeat=2):
        c=s-a-b
        if not b<=c<=21 or a>b:
            continue
        d=3*(a*a+b*b+c*c)-s*s
        if d>1336:
            continue
        n=ways(row,(a,b,c))
        if switching:
            n=max(n-9,0)
        out[d]=min(n,out.get(d,n))
    return out


def min_product(x,y):
    out={}
    for i,v in x.items():
        for j,w in y.items():
            if i+j<=1336:
                out[i+j]=min(v*w,out.get(i+j,v*w))
    return out


def stabilizer(row):
    demand(len(row)==111, "a length-111 row is required")
    c=sum(i*t for i,t in enumerate(row))%111
    r=row[c:]+row[:c]
    return tuple(u for u in range(1,111) if gcd(u,111)==1 and
                 all(r[i*u%111]==v for i,v in enumerate(r)))


def upper_symmetry(row):
    group=stabilizer(row)
    demand(all(u%3==1 and pow(u,6,37)==1 for u in group), "unexpected projected stabilizer")
    m=sum(abs(v)==1 for v in row)
    e=sum(abs(v)==1 for v in row[::37])
    ans=0
    if 10 in group:
        demand((m-e)%3==0)
        ans+=3*3**(e+(m-e)//3)
    if 73 in group:
        demand((m-e)%2==0)
        ans+=3**(e+(m-e)//2)
    return ans


def table(x,switching):
    z={0:1}
    for j in range(3):
        z=min_product(z,minima(x[j::3],switching and j<2))
    bad=upper_symmetry(x)
    return {d:max(0,(v//4 if switching else v)-bad) for d,v in z.items()}


def bound(pair):
    check(*pair)
    a,b=pair
    ab=min_product(table(a,True),table(b,False))[1336]
    ba=min_product(table(a,False),table(b,True))[1336]
    return max(ab,ba)


if __name__=="__main__":
    import sys
    seen=set()
    for pair in json.loads(Path(sys.argv[1]).read_text()):
        triples=tuple(tuple(sorted(project(x,3))) for x in pair)
        demand(triples not in seen)
        seen.add(triples)
        n=bound(pair)
        print(*triples,n.bit_length()-1,n)
    demand(len(seen)==9)
