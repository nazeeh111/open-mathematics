"""Independent volume checks for the inversion and order-three test.

Fix the column at zero and count 111-projections by generating functions.
The exhaustive 111 comparisons are in inversion.cpp, replay with --inversion.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from math import prod
import json
from hashlib import sha256
from pathlib import Path
from lift import demand,check,project

E=Path(__file__).resolve().parents[1]/'evidence'
ODD=tuple(x for x in range(-21,22,2) if x%6 in (1,5))
COLS=list(product((-3,-1,1,3),repeat=3))
PALEY='363636 5636363636363'


def corr(x):
    return tuple(sum(x[j]*x[j-s]for j in range(9))for s in range(5))


def profiles():
    # The unordered triple on the second side is fixed by the first.
    # The possible singleton totals have no constraint from the partner
    # here other than the three-class equation.
    partners=defaultdict(list)
    for a,b in product(range(-21,22,2),repeat=2):
        c=1-a-b
        if a<=b<=c<=21:partners[446-a*a-b*b-c*c].append((a,b,c))
    shapes=defaultdict(list)
    for u in range(-11,22,12):
        for v,q,r,s in product(ODD,repeat=4):
            if (q,r,s)>min((r,s,q),(s,q,r)):continue
            x=(u,q,r,v,s,s,v,r,q)
            if sum(x)!=1 or sum(t*t for t in x)>585:continue
            h=sum(t*t for t in project(x,3))
            if h in partners:
                a,*t=corr(x)
                for k in partners[h]:
                    shapes[k,(594-a,)+tuple(-74-i for i in t)].append(x)
    seen=set()
    for k in {i for i,h in shapes}:
        rows=[[(a,b,c-a-b)for a,b in product(ODD,repeat=2)if c-a-b in ODD]for c in k]
        for l in product(*rows):
            y=sum(zip(*l),())
            for x in shapes.get((k,corr(y)),()):
                check(list(x),list(y))
                demand(tuple(project(x,3))==(3,-1,-1) and k==(-11,-5,17))
                demand([1 if i%6==1 else -1 for i in k]==[1,1,-1])
                seen.add((x,y))
    print('inversion, length 9:',len(seen),'pairs')
    demand(len(seen)==12)
    return seen


def margins():
    lines=(E/'six-three.pairs').read_text().splitlines()
    demand(len(set(lines))==len(lines)==94)
    cases={s for s in lines if s.split()[1][0]=='5'}
    demand(PALEY in cases and len(cases)==55)
    return sorted(cases-{PALEY})


@cache
def counts(digits,inversion):
    # Coefficients in the variables for totals on t=0,1 and the
    # number of letters with magnitude 3 on representatives.
    if not digits:return {(0,0,0):1}
    z=Counter()
    c=2*int(digits[0])-9
    for u,v,w in COLS:
        if u+v+w!=c:continue
        h=sum(abs(t)==3 for t in (u,v,w))
        for (a,b,k),n in counts(digits[1:],inversion).items():
            if k+h<=(9 if inversion else 18):
                z[a+u,0 if inversion else b+v,k+h]+=n
    return dict(z)


def expected(line):
    x,y=line.split()
    demand(len(x)==6 and len(y)==13 and sum(int(i)for i in x)==27 and
           sum(int(i)for i in y[1:])==54)
    a=counts(''.join(sorted(x)),True)
    b=counts(''.join(sorted(y[1:])),False)
    return {n:(a[0,0,n],b.get((-4,-2,18-2*n),0)) for n in range(10)if (0,0,n)in a}


def pa_check(catalog):
    # At P=16 test all centers for the affine reflection. It is
    # unaffected by the independent changes of origin and orientation.
    items=catalog[8]
    demand(len(items)==24)
    for a,b in items:
        demand(all(any(a[j]!=a[(s-j)%111] for j in range(111))for s in range(111)))


def read():
    raw=(E/'inversion.json').read_bytes()
    demand(sha256(raw).hexdigest()=='c5b36bd576f17697c1fc6d0b0e8df1be97a59b4b11389cbfca0c467fa0f8e36b',
           'archived transcript digest')
    return json.loads(raw)


def verify(catalog=None,data=None):
    if data is None:data=read()
    canonical=json.dumps(data,sort_keys=True,separators=(',',':')).encode('ascii')
    demand(sha256(canonical).hexdigest()=='283b4cdfe30bfd31a41a7bb442ed7b755e72f1f1303e349bedf3e8b99a710cb6',
           'altered transcript')
    if catalog is None:
        import census
        catalog=census.verify(census.read())
    profiles()
    pa_check(catalog)
    demand(sorted(data)==margins())
    total=[0,0,0,0,0]
    # Check the evaluation at a primitive root without a primality
    # assumption: the geometric sum must vanish.
    p,h=255297337,138294183
    demand(pow(h,111,p)==1 and sum(pow(h,i,p) for i in range(111))%p==0)
    for key,rows in sorted(data.items()):
        goal=expected(key)
        demand(len(goal)==len(rows))
        prev=0
        for n,line in zip(sorted(goal),rows):
            tag,i,a,b,e,s=line.split()
            demand(tag=='split' and int(i)==n and (int(a),int(b))==goal[n])
            demand(prev<=int(e)<=prev+int(a)*int(b) and int(s)==0)
            prev=int(e)
            for j,count in enumerate((1,int(a),int(b),int(a)*int(b))):total[j]+=count
        total[4]+=prev
    demand(total==[512,10455742,54123277002,35858339817831,140599])
    print('inversion: splits, first, second, product, modular hits',*total)
    return total


def replay(cache):
    rec=read()
    for k in margins():
        f=cache.folder/'inversion-input'
        f.write_text(k+'\n')
        cache.job('inversion-'+k.replace(' ','-'),[cache.compile('inversion')],stdin=f,
                  out=('\n'.join(rec[k])+'\n').encode())


if __name__=='__main__':verify()
