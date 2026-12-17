"""Replay a stationary allocation by distributing two vectors of counts.

Only the printed endpoints are required. This program does not construct
a matrix of derivatives, solve linear equations or iterate a fixed point.
"""
from collections import Counter,defaultdict
from math import prod
from hashlib import sha256
import json

if not __debug__:raise RuntimeError('assertions required')


def short_lists(doc,books,unpack,requests):
    data={}
    for w in requests:
        if len(w)!=1:continue
        k=w[0]
        if k<0:
            data[w]={(0,):{0:1}}
        elif k>1:
            data[w]={(i,):unpack(v,k) for i,v in enumerate(books[k])}
        else:
            n,a,d=map(len,doc['factors'][1:4])
            assert (n,a+d)==(322,45)
            data[w]={(0,):{1:n},(1,):{1:a+d}}
    return data


def confirm(doc,left,right,lists,panels,plan,claim):
    atom=10**45
    base=10**30
    mass=10**42
    x=plan['x']
    rate=plan['numerator']
    assert 3*base<rate<4*base and rate==claim['rate']
    assert len(x)==18 and all(0<n<2*base for n in x)
    states=[()]+[(k,q) for k in range(1,10) for q in range(2)]
    selected=plan['policies']
    assert len(selected)<=512
    assert all(() in t for t in right)
    for t in states:
        assert any(any((s[0] if s else ())==t for s in block) for block in left)
    encoded=[]
    for i,rows in enumerate(right):
        encoded.extend([0,i,s,k,c] for s,b in rows.items() for k,c in b.items())
    for w,items in lists.items():
        encoded.extend([1,w,s,k,c] for s,b in items.items() for k,c in b.items())
    probe=sha256(json.dumps(sorted(encoded)).encode()).hexdigest()
    print('scheduled profile digest',probe,flush=True)

    # Direct verification of all powers against a common integer numerator.
    fine=10**350
    grid=[fine]
    for j in range(1,61):
        z=(grid[-1]*10**150)//rate**5
        assert z*rate**(5*j)<=fine*base**(5*j)
        grid.append(z)
    def evalp(layer):
        assert all(v>0 and 0<=i<=60 for i,v in layer.items())
        return atom*sum(grid[i]*v for i,v in layer.items())//fine

    # A schedule instruction and a choice of roles determine a multiset
    # of positive first types in the parent. Keep their order here.
    options=defaultdict(list)
    for g,actions in enumerate(selected):
        assert 1<=len(actions)<=512 and sum(a[0] for a in actions)==mass
        for cnt,pos,*w in actions:
            assert cnt>0 and 0<=pos<len(w)<=4
            assert all(1<=k<=9 for k in w) or (len(w)==1 and -9<=w[0]<0)
            for rs,poly in lists[tuple(w)].items():
                uses=tuple((k,r) for j,(k,r) in enumerate(zip(w,rs,strict=True)) if j!=pos)
                num=evalp(poly)*cnt
                den=mass
                for k,r in uses:
                    num*=x[2*k-2+r]
                    den*=base
                val=num//den
                assert val>0
                options[g,rs[pos]].append((val,uses))
    D={s:sum(v for v,_ in row) for s,row in options.items()}
    # Keep the Cartesian expansion of the left and right signatures.
    products=defaultdict(list)
    for i,j in doc['scheme']['rows']:
        a=[(s,evalp(p)) for s,p in left[i].items()]
        b=[(v,evalp(p)*prod(D.get(q,0) for q in v)*atom**(2-len(v))) for v,p in right[j].items()]
        for s,m in a:
            products[s].extend((m*n,v) for v,n in b if m*n)
    Z={s:sum(n for n,_ in r) for s,r in products.items()}
    plain={s:m//atom**3 for s,m in Z.items()}
    assert len(Z)==139 and min(plain.values())>0
    groups=defaultdict(list)
    for s,m in plain.items():
        if len(s)<2:groups[s[0] if s else ()].append((m,s,None))
    for (stage,t,k),(n,vals) in panels.items():
        if stage!=1:continue
        items=[]
        for j,poly in vals.items():
            seq=((t,(k,1)),)*j+((t,(k,0)),)*(n-j)
            items.append((evalp(poly)*prod(plain[s] for s in seq),seq))
        total=sum(v for v,_ in items)
        a,b=0,1
        while b**n*atom<=total:b*=2
        while b>a+1:
            c=(a+b)//2
            if c**n*atom<=total:a=c
            else:b=c
        assert 0<a and a**n*atom<=total<(a+1)**n*atom
        groups[t].append((a,None,(n*total,items)))
    amounts={t:sum(v for v,_,_ in row) for t,row in groups.items()}
    assert [amounts[t] for t in states]==claim['weights']

    unit=10**75
    extra=10**80
    def propagate(vector,up):
        def part(n,a,b):
            return (n*a+up*(b-1))//b
        pending=Counter()
        for s,c in zip(states,vector,strict=True):
            for weight,one,many in groups[s]:
                first=part(c*extra,weight,amounts[s])
                if many is None:
                    pending[one]+=first
                else:
                    denominator,terms=many
                    for m,seq in terms:
                        each=part(first,m,denominator)
                        for sig in seq:pending[sig]+=each
        request=Counter()
        for sig,n in pending.items():
            for amount,terms in products[sig]:
                occ=part(n,amount,Z[sig])
                for t in terms:request[t]+=occ
        taken=Counter()
        for r,n in request.items():
            for val,terms in options[r]:
                count=part(n,val,D[r])
                for t in terms:taken[t]+=count
        return [taken[t] for t in states[1:]]

    lo,hi=claim['low'],claim['high']
    assert len(lo)==len(hi)==19 and lo[0]==hi[0]==unit
    assert all(0<a<=b for a,b in zip(lo,hi))
    below=propagate(lo,0)
    above=propagate(hi,1)
    assert all(m>=v*extra for m,v in zip(below,lo[1:],strict=True))
    assert all(m<v*extra for m,v in zip(above,hi[1:],strict=True))
    print('direct lower and strict upper inequalities for all 18 types',flush=True)
    result=[]
    for j,s in enumerate(states):
        lower=amounts[s]*base*sum(lo)
        cost=atom*(base*unit if j==0 else x[j-1]*sum(hi[2*s[0]-1:2*s[0]+1]))
        assert lower*10**12>cost*(10**12+1)
        result.append((lower-cost)*10**35//cost)
    assert result==claim['margins'] and min(result)>10**23
    print('PASS stationary',rate,'least relative gain',min(result),flush=True)
