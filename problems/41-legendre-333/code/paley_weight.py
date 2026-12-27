"""Count the labeled sign pairs represented by the residual jobs and the preceding exclusion."""
from itertools import permutations
from functools import cache
from math import comb,prod

@cache
def ways(p,q,d):
    # Positive and negative majorities have the indicated difference
    # of exceptional-position counts at each depth.
    def multinomial(n,a,b,c):
        assert a+b+c==n
        return 0 if min(a,b,c)<0 else comb(n,a)*comb(n-a,b)
    total=0
    for i in range(p+1):
        for j in range(p-i+1):
            u=(i,j,p-i-j)
            v=tuple(a-b for a,b in zip(u,d))
            total+=multinomial(p,*u)*multinomial(q,*v)
    return total


def sizes(a,x):
    out=[]
    for t in range(3):
        # Choose the least site of each noncentral multiplier orbit.
        vals=[a[h]for h in range(t,111,3)if h%37 and h<10*h%111 and h<100*h%111]
        assert len(vals)==12
        base=sum(1 if u>0 else -1 for u in vals)
        d=[]
        for r in range(t,9,3):
            sign=1 if x[r]%6==1 else -1
            assert (3*base-x[r]+sign)%6==0
            d.append((3*base-x[r]+sign)//6)
        out.append(ways(vals.count(1),vals.count(-1),tuple(d)))
    return tuple(out)


def verify(plans):
    import census
    import paley_inputs as pi
    import six_lifts as six
    def weight(i,p):
        count=prod(len(set(permutations(v)))for v in census.GOALS[i][:2])
        return 2*count*27*len(census.orbit(i,p))
    templates,jobs=plans
    weights={}
    for j,(i,k,s,n,a,b) in enumerate(templates):
        weights[j]=weight(i,(a,b)[::1-2*s])
    old=0
    for p in six.templates:
        a,b=(tuple(six.sequence(w))for w in p)
        total=sum(prod(sizes(a,x))*prod(sizes(b,y))for x,y in pi.margins(0))
        old+=total*weight(0,(a,b))
    kept=0
    for j,x,ys,ns in jobs:
        i,k,s,n,a,b=templates[j]
        assert sizes(a,x)==tuple(ns)
        kept+=weights[j]*prod(ns)*sum(prod(sizes(b,y))for y in ys)
    print('Labeled sign lifts, previous and remaining',old,kept)
    assert old==35300222359635407571957888 and kept==257699235660653604846483504
    assert old+kept==292999458020289012418441392
    return old,kept
