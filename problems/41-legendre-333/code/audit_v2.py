"""Audit the tests in arXiv:2607.20765v2, with its numbering.

There is no assumption that the multiplier group of either word is
nontrivial. The five SAT cases also have a direct mathematical proof.
"""
from collections import Counter
from pathlib import Path
from math import gcd
from itertools import product
from audit import GEN,ORBITS,require,square_count

E=Path(__file__).resolve().parents[1]/'evidence'


def row_counts(h):
    vals={k*h+s for k in range(-36//h,36//h+1,2) for s in (-1,1)}
    a=Counter({(0,0):1})
    for _ in range(9):
        b=Counter()
        for (s,q),r in a.items():
            for v in vals:
                if q+v*v<=594:b[s+v,q+v*v]+=r
        a=b
    free={q for s,q in a}
    mass={q for s,q in a if abs(s)==1}
    def size(allow):
        return sum(r for (s,q),r in a.items() if abs(s)==1 and allow(594-q))
    return len(vals),square_count(vals),size(lambda q:True),size(free.__contains__),size(mass.__contains__)


def group(gens):
    # Build all products with generator exponents reduced by their orders.
    powers=[]
    for b in gens:
        x=[1]
        while x[-1]*b%333!=1:x.append(x[-1]*b%333)
        powers.append(x)
    def multiply(row):
        x=1
        for i in row:x=x*i%333
        return x
    return {multiply(q)for q in product(*powers)}


def cycles(H):
    out=[]
    unseen=set(range(333))
    while unseen:
        i=min(unseen)
        o={i*u%333 for u in H}
        require(o<=unseen)
        unseen-=o
        out.append(sorted(o))
    return out


def check():
    expected={4:(20,9,2428992,1466352,1225440),6:(14,1,148428,87948,87948),
              9:(10,1,5292,5292,5292)}
    for h,v in expected.items():
        require(row_counts(h)==v)
        print('value test',h,*v)
    require(square_count(range(1,38,2))==842)
    a=[-21,1,5,1,1,5,5,1,3]
    b=[-3,5,-1,-3,1,-3,3,-1,1]
    require(abs(sum(a))==abs(sum(b))==1)
    require(all(sum(sum(c*d for c,d in zip(x,x[j:]+x[:j]))for x in (a,b))==
                668*(j==0)-74 for j in range(9)))
    print('free odd control verified, signed sums',sum(a),sum(b))
    ids=set()
    tags={12:'17 displacement',6:'value 4',8:'value 6'}
    for i in (25,26,27,29):tags[i]='full image'
    for i in (16,17,18,24):tags[i]='sum mod 24'
    for i in (11,15,19,23,28):tags[i]='PB bound'
    for i in (13,14,20,21,22):tags[i]='DRAT'
    for i,gen in enumerate(GEN):
        H=group(gen)
        z=cycles(H)
        h=len({u%9 for u in H})
        k=len({u%37 for u in H})
        require(len(z)==ORBITS[i]and all(gcd(t,333)==1 and t%3==1 for t in H))
        ids.add(frozenset(H))
        rem={0}
        label=[None]*333
        for j,o in enumerate(z):
            rem={(a+s*len(o))%24 for a in rem for s in (-1,1)}
            for t in o:label[t]=j
        if i in (16,17,18,24):require(rem==set(range(3,22,2)))
        if i in (6,8,12):require(h==1 and k=={6:4,8:6,12:9}[i])
        if i in (25,26,27,29):require(k==36)
        if i in (13,14,20,21,22):require(k%9==0)
        fixed=sum(label[t]==label[(t+111)%333]for t in range(333))
        upper=2*(333-fixed)
        if i in (2,7,11,15,19,23,24,28,29):require(upper==222)
        print('ID',i,'size',len(H),'orbits',len(z),'images',h,k,
              '111 PB bound',upper,'v2',tags.get(i,'open'))
    require(len(ids)==30 and len(tags)==21 and all(len(group(GEN[i]))<9
            for i in set(range(30))-set(tags)))
    require(sorted(set(range(30))-set(tags))==[0,1,2,3,4,5,7,9,10])


def replay(cache):
    cache.job('v2-values',[cache.compile('audit_values')],out=(E/'audit-values.txt').read_bytes())


if __name__=='__main__':check()
