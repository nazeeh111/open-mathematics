"""Exact thinning-law checks, including both labels and actual oracle runs."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
import json

from learner import positions, predict
from thinning import learn, parameters
from audit import monotone


def parts(mask):
    support=mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask-1)&support


def law(f,allbits,x,fixed,p):
    """Probability q and masses of successful retained bits before minimization."""
    available = (x if f[x] else ~x)&allbits&~fixed
    mass = Q(0)
    retained = Counter()
    best = allbits.bit_count()
    for s in parts(available):
        image = (x&fixed)|(s if f[x] else (allbits^fixed^s))
        if f[image]!=f[x]:
            continue
        best = min(best,s.bit_count())
        z = p**s.bit_count()*(1-p)**((available^s).bit_count())
        mass+=z
        for bit in positions(s):
            retained[bit]+=z
    assert mass>=p**best and mass>0
    return mass,retained


def check_laws():
    checks = Counter()
    for mask in range(64):
        assert set(parts(mask))=={s for s in range(64) if s&mask==s}
    for n in range(1,5):
        allbits=(1<<n)-1
        for f in monotone(n):
            for p in (Q(1,4),Q(1,128)):
                for x,y in enumerate(f):
                    q,hits=law(f,allbits,x,0,p)
                    for i in positions(allbits):
                        child,_=law(f,allbits,x,i,p)
                        assert child>=q
                        if bool(x&i)==y:
                            r=hits[i]/q
                            assert r>=p and q*r==p*child
                            checks["yes" if y else "no"]+=1
                        else:
                            assert child==q and not hits[i]
                            checks["unchanged"]+=1
    return dict(checks)


def samples():
    cases=[]
    for name,n,leaves,alpha,fun in (
        ("or",6,7,Q(1,2),lambda x:bool(x)),
        ("and",6,7,Q(1,2),lambda x:x==63),
        ("list",12,13,Q(1,2),lambda x:bool(x&64) or x|64==4095)):
        cfg=parameters(n,leaves,Q(1,8),1,alpha)
        assert 64<=alpha*(1<<cfg["bits"])
        assert 4*leaves<=1<<cfg["bits"]
        words=[]
        def oracle(x):
            assert 0<=x<1<<n
            words.append(x)
            return fun(x)
        tree,report=learn(n,leaves,Q(1,8),1,alpha,oracle,coins=Random(12+n))
        assert report["queries"]==len(set(words))==len(words)
        miss=sum(predict(tree,x)!=fun(x) for x in range(1<<n))
        assert not miss and report["depth"]<=cfg["depth"]
        assert report["leaves"] == leaves
        cases.append(dict(example=name,params=cfg,stats=report,errors=miss))
    assert cases[0]["stats"]["group"] and cases[1]["stats"]["group"]
    assert cases[2]["stats"]["single"]
    return cases


if __name__=="__main__":
    if not __debug__:
        raise ValueError("run without -O")
    print(json.dumps(dict(counts=check_laws(),cases=samples()),indent=2,sort_keys=True))
