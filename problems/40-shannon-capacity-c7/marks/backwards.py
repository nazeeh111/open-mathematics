"""A second check on the allocation, using frequencies instead of derivatives.

All frequencies are propagated as lower and upper integer bounds. No
automatic differentiation, gradients, floating-point numbers or optimization
routines are used here. The input dictionaries are the checked integer
weights in units of 10^-45.
"""
from collections import defaultdict, Counter
from math import prod, isqrt


def recheck(layout,inputs,groups=None):
    if not __debug__:
        raise RuntimeError('assertions required')
    c,h,local,second=inputs
    F=10**45
    unit=10**105
    delta=layout['denominator']
    widths=range(1,10)
    gamma=layout['prices']
    result_scale=10**35
    # A summand of a right mark specifies all occupied anchor widths.
    resources=defaultdict(list)
    prob=Counter()
    for n,j,*b in layout['right']:
        assert 0<=j<len(b)<=4 and n>0
        prob[b[j]]+=n
        for seq,m in h[tuple(b)].items():
            p,q=n*m,delta
            others=[]
            for i,(k,r) in enumerate(seq):
                if i==j:continue
                others.append(k)
                p*=delta*c[k,r]
                q*=F*gamma[k-1]
            resources[seq[j]].append((p//q,others))
    assert all(prob[k]==delta for k in widths)
    D={s:sum(v for v,_ in rows) for s,rows in resources.items()}

    # A left signature selects its left block and a right signature.
    candidates=defaultdict(list)
    for i,j in layout['rows']:
        for sig,l in local[i].items():
            for tau,r in local[j].items():
                candidates[sig].append((l*r*prod(D[t] for t in tau)*F**(2-len(tau)),tau))
    U={s:sum(m for m,_ in row) for s,row in candidates.items()}
    u=F**4
    # A secondary signature is generated four at a time. Its probability
    # comes from the full quartet before rounding.
    possibilities=defaultdict(list)
    size=4*F**2*u**4 if groups is None else F
    def population(sig):
        term=U.get(sig,0)
        return term if groups is None else term//F**3
    for sig,v in U.items():
        if len(sig)==1:
            w=v*(size//u) if groups is None else population(sig)
            possibilities[sig[0]].append((w,None))
    for t,k in second:
        if groups is None:
            entries=h[(k,)*4].items()
            n=4
        else:
            n,p=groups[1,t,k]
            entries=[(((k,0),)*(n-j)+((k,1),)*j,v) for j,v in p.items()]
        rows=[(w*prod(population((t,v)) for v in seq),seq) for seq,w in entries]
        W=sum(m for m,v in rows)
        if groups is None:
            denom=F*u**4
            coeff=isqrt(isqrt(F**4*denom**3//W**3))
            assert coeff**4*W**3<=F**4*denom**3<(coeff+1)**4*W**3
            assert size==4*F*denom
            item=4*coeff*W
        else:
            item=root(W,n,F)
        possibilities[t].append((item,(W,rows)))
    E={s:sum(n for n,_ in terms) for s,terms in possibilities.items()}

    z=Counter()
    for n,*b in layout['left']:
        for k in b:z[k]+=n
    z[0]=delta-sum(z.values())
    assert min(z.values())>0 and len(z)==10
    # A frequency window has an integer lower and upper endpoint.
    def divide(interval,x,y):
        lo,hi=interval
        assert lo>=0 and hi>=lo and x>=0 and y>0
        return lo*x//y,-(-hi*x//y)
    def put(store,key,interval):
        a,b=store.get(key,(0,0))
        store[key]=a+interval[0],b+interval[1]
    def hits(n):
        return divide((unit,unit),n,delta)

    def loss(n,a,b):
        assert a>0 and b>0
        return result_scale*n*(a-b)//(delta*a)
    profits=[loss(z[0],population(())*delta,(u if groups is None else F)*z[0])]
    first={}
    for n,*b in layout['left']:
        choices=[]
        for seq,m in h[tuple(b)].items():
            choices.append((m*prod(E[t] for t in seq),seq))
        value=sum(m for m,_ in choices)
        profits.append(loss(n,value*delta**len(b),F*size**len(b)*prod(z[k] for k in b)))
        for m,seq in choices:
            ratio=divide(hits(n),m,value)
            for t in seq:put(first,t,ratio)
    level={():hits(z[0])}
    for t,v in first.items():
        for p,aux in possibilities[t]:
            current=divide(v,p,E[t])
            if aux is None:
                put(level,(t,),current)
            else:
                W,rows=aux
                for weight,seq in rows:
                    if not weight:continue
                    rf=divide(current,weight,len(seq)*W)
                    for r in seq:put(level,(t,r),rf)
    assert sum(lo for lo,hi in level.values())<=unit<=sum(hi for lo,hi in level.values())
    requests={}
    for seq,v in level.items():
        if not v[1]:continue
        for n,rights in candidates[seq]:
            freq=divide(v,n,U[seq])
            for tag in rights:put(requests,tag,freq)
    supply={}
    for s,v in requests.items():
        for n,others in resources[s]:
            freq=divide(v,n,D[s])
            for k in others:put(supply,k,freq)
    a=sum(lo for lo,hi in supply.values())
    b=sum(hi for lo,hi in supply.values())
    assert 0<c[()]<F and 0<a<=b and b*F<4*unit*(F-c[()])
    for k in widths:
        lo,hi=supply[k]
        assert 0<lo<=hi
        # Lower bound A_k - A_k^2/(K gamma_k).
        ratio=a*F*gamma[k-1]
        penalty=hi*hi*delta*(F-c[()])
        profits.append(result_scale*(lo*ratio-penalty)//(ratio*unit))
    return sum(profits),supply,unit


def root(total,n,unit):
    assert total>=unit and 1<=n<=24
    a,b=0,2
    while b**n*unit<=total:b*=2
    while b-a>1:
        x=(a+b)//2
        if x**n*unit<=total:a=x
        else:b=x
    return a


def alternative_inputs(layout,A,P,J,groups,numer):
    # Use an independent grid comparison, by exact integer powers
    # with common denominator numer^(5*d). The result has to survive
    # a downward rounding of the powers at precision 10^350.
    unit=10**45
    den=10**30
    hunit=10**350
    factors=[hunit]
    for i in range(60):
        x=den**5*factors[-1]//numer**5
        assert x*numer**(5*(i+1))<=hunit*den**(5*(i+1))
        factors.append(x)
    def wt(poly):
        return (sum(factors[i]*x for i,x in poly.items())*unit)//hunit
    H={w:{tuple(zip(w,tag)):wt(pol) for tag,pol in entry.items()} for w,entry in J.items()}
    table={key:(m,{j:wt(poly) for j,poly in hist.items()}) for key,(m,hist) in groups.items()}
    V=[{key:wt(pol) for key,pol in joined.items()} for joined in A]
    y=list(map(wt,P))
    f=Counter()
    for i,j in layout['rows']:
        for s,w in V[i].items():f[s]+=w*y[j]
    base=Counter({k:v//unit for k,v in f.items()})
    tags=sorted({(s[0],s[1][0]) for s in base if len(s)==2})
    c=Counter({s[0]:v for s,v in base.items() if len(s)==1})
    for s,k in tags:
        n,rel=table[0,s,k]
        mixed=sum(m*base[s,(k,0)]**(n-j)*base[s,(k,1)]**j for j,m in rel.items())
        c[s]+=root(mixed,n,unit)
    c[()]=base[()]
    return (dict(c),H,V,tags),table
