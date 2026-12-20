"""Order-37 characters of the two lower projections."""
from collections import Counter
from functools import cache
from itertools import product
from math import prod
import three_partner as t
from quartic import root,lift_root
from one_cases import mass

if not __debug__:
    raise SystemExit('Enable assertions.')


@cache
def ray(p):
    z=root(p)
    g=sum((-1)**i*pow(z,1<<i,p)for i in range(36))%p
    assert g*g%p==37
    a=(5+g)*pow(5-g,-1,p)%p
    b=(6+g)*pow(6-g,-1,p)%p
    u=pow(a*pow(b,21,p),(p-1)//37,p)
    return next(k for k in range(37) if pow(z,k,p)==u)


def places(w,ps):
    for p,e in Counter(ps).items():
        if p%37!=1:continue
        r=lift_root(p,e)
        n=0
        for h in (1,2,4,8,16,32):
            z=pow(r,h,p**e)
            v=0
            for j in reversed(w):v=(v*z+j)%(p**e)
            if v%p:continue
            r0=sum(v%p**k==0 for k in range(1,e+1))
            yield p,h,r0
            n+=r0
        assert n==e


def terms(w,ps,mixed):
    """Second character and differences satisfying the first."""
    choices=[]
    for p,h,e in places(w,ps):
        alpha=t.kappa(p)*pow(h,31,37)%37
        beta=ray(p)*pow(h,17,37)%37
        m=2 if mixed else 1
        step=2 if mixed and p%3==2 else 1
        triple=[]
        for a,b,c in product(range(0,m*e+1,step),repeat=3):
            if min(a,b,c):continue
            term=((p,h,b-a,c-b,a-c),)if a+b+c else ()
            triple.append((alpha*(a+10*b+26*c)%37,beta*(a+26*b+10*c)%37,term))
        choices.append(triple)
    for a in product(*choices):
        if sum(u for u,v,w in a)%37:continue
        diffs=sum((w for u,v,w in a),())
        if diffs:yield sum(v for u,v,w in a)%37,diffs


def possible(x):
    a=tuple(2*int(i)-9 for i in x)
    w=mass(tuple(1 if y%4==1 else -1 for y in a))
    return w in {1:(-11,1,13),-5:(-7,5),7:(-7,)}[a[-1]]


def only_x(needed=None):
    result=[]
    for k,ps,xs,ys in t.read()['data']:
        selected=[x for x in xs if possible(x) and (needed is None or x in needed)]
        if not selected:continue
        n=prod(ps)
        powers=None
        for x in selected:
            if needed is None and n%3==0:
                result.append((x,n,(1<<37)-1))
                continue
            a,_,offset=t.signature(x)
            assert a==k
            if needed is not None:
                w=t.expand(k)
                raw=[w[j*pow(2,-offset,37)%37]for j in range(37)]
                opt=list(terms(raw,ps,False))
                assert opt
                result.append((x,n,opt))
            else:
                if powers is None:
                    powers={u for u,r in terms(t.expand(k),ps,False)}
                    assert powers
                mask=sum(1<<v for v in {(2*u*pow(2,-17*offset,37))%37 for u in powers})
                result.append((x,n,mask))
    return sorted(result)


def charges():
    v=only_x()
    assert len(v)==31335
    return ''.join(f'{x} {n} {m}\n' for x,n,m in v).encode()
