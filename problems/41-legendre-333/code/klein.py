"""Two independent PSD screens for simultaneous coordinate reflections."""
from collections import Counter
from itertools import product
from math import factorial,gcd,prod
from pathlib import Path

from lift import demand


E=Path(__file__).resolve().parents[1]/'evidence'
CENTER=(1,-1,1,-1)
N=4**9


def codes(m):
    for a in range(m+1):
        for b in range(m-a+1):
            for c in range(m-a-b+1):
                yield a,b,c,m-a-b-c


def raw(v):
    return factorial(sum(v))//prod(factorial(n)for n in v)


def necklace(v):
    counts=0
    for j in range(9):
        r=9//gcd(9,j)
        if all(x%r==0 for x in v):counts+=raw(tuple(x//r for x in v))
    demand(counts%9==0)
    return counts//9


def cases():
    rows=(E/'klein.txt').read_text().splitlines()
    demand(rows[:5]==['nine 3 35 102','nine -5 30 66','nine 11 31 72','nine -13 25 48','cases 38'])
    demand(rows[-1]=='all 2125896664 0')
    sizes=Counter()
    for x in codes(9):
        n=necklace(x)
        for y in codes(9):sizes[tuple(u-v for u,v in zip(x,y))]+=n*raw(y)
    demand(sum(sizes.values())==7639924736)
    total=count=0
    seen=set()
    for row in rows[5:-1]:
        k,*z=row.split()
        vals=list(map(int,z))
        d=tuple(vals[:4])
        hits,number,reached=vals[4:]
        demand(d not in seen and k=='tested' and reached==0 and sizes[d]==number>0)
        total+=number
        count+=hits
        seen.add(d)
    demand(len(seen)==38 and total==2125896664 and count==288)


def verify():
    cases()
    rows=(E/'klein-alt.txt').read_text().splitlines()
    demand(rows[-1]=='test 29144 7639924736 1276 271')
    demand(len(set(rows))==len(rows)==272)
    cs=list(map(int,(E/'cosines.txt').read_text().split()[1:]))
    demand(len(cs)==333)
    # Rebuild each spectrum directly from signs with the alternate
    # cosine-product convention, including the base term at j != 0.
    reps=[pow(2,i,37)for i in range(18)]
    coeff=[[cs[37*(h*r%9)]for r in range(1,5)]for h in range(1,5)]
    by_d=[[cs[9*((d*j)%37)]*(-1)**i for i,j in enumerate(reps)] for d in reps]
    energy=[]
    for row in rows[:-1]:
        tag,s,t=row.split()
        a,b=int(s),int(t)
        demand(tag=='row' and min(a,b)>=0 and max(a,b)<N)
        demand(b==max((b>>(2*i))|((b%(4**i))<<(18-2*i)) for i in range(9)))
        color=[((a,b)[i%2]>>(2*(i//2)))&3 for i in range(18)]
        d=[sum((-1)**i for i,k in enumerate(color)if k==j)for j in range(4)]
        u=[c-4*k for c,k in zip(CENTER,d)]
        energy.append(1+2*sum(t*t for t in u))
        for v,w in product(coeff,by_d):
            tot=10**6*(10**6+2*sum(c*x for c,x in zip(CENTER,v))-4*sum(w))
            val=tot-8*sum(x*v[k] for x,k in zip(w,color))
            demand(abs(val)<=25846100000000)
    demand(min(energy)==3273 and max(energy)==5481)
    print('two-reflection screen',len(energy),'rows, minimum length-nine energy',min(energy))


def replay(cache):
    for v in ('klein','klein_alt'):
        cache.job(v,[cache.compile(v)],stdin=E/'cosines.txt',
                  out=(E/(v.replace('_','-')+'.txt')).read_bytes())


if __name__=='__main__':
    verify()
