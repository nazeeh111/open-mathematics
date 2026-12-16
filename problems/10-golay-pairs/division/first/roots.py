from tests import *
def step(fs,q,p):
    result={}
    for (a,lam),rows in fs.items():
        for eps in (1,-1):
            kids={(x+y,tuple(eps*i for i in x+neg(y))) for x,y in rows}
            by_f=filters(kids,p)
            assert len(by_f)==1
            (b,mu),r=by_f.popitem()
            assert (b,mu) not in result
            assert len(b)==len(a)+q
            result[b,mu]=r
    return result
def run(maxj):
    pairs=load()
    with open('cases.txt','w') as out:
        for p in (5,13):
            q=2*p
            fs=filters(pairs[q],p)
            for j in range(maxj+1):
                assert len(fs)==(1<<j)*len(pairs[2*p])//4
                print('p',p,'j',j,'q',q,'filters',len(fs),'degrees',dict(sorted(Counter(len(a)-1 for a,l in fs).items())),flush=True)
                for (a,lam),rows in fs.items():
                    assert len(rows)==4
                    assert gcd(*(i for i,v in enumerate(a) if v))==1
                    x,y=next(iter(rows))
                    assert rows=={(x,y),(neg(x),neg(y)),perp(x,y),perp(neg(x),neg(y))}
                    assert not any(lagpair(x,y))
                    print(p,q,len(a)-1,lam,*a,file=out)
                    for x,y in sorted(rows):
                        print(signs(x),signs(y),file=out)
                if j<maxj:
                    fs=step(fs,q,p)
                    q*=2
run(3)
