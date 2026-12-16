"""Fixed modulus five, with unbounded minimum length as the degree grows."""
from filters import *

def example(q,u,v,m,lam):
    x,y=u+v,u+scale(v,-1)
    assert golay(x,y) and (lam*lam+1)%m==0 and q%m==0
    s=tuple((a-lam*b)%m for a,b in zip(u,v[::-1]))
    w=s+tuple(lam*a%m for a in s[::-1])
    assert w==tuple((a+lam*b)%m for a,b in zip(x,y[::-1]))
    assert accepts(x,y,w,lam,m)
    # Leading and trailing q positions of any shorter solution are forced to conflict.
    assert w[0] and w[-1]
    assert all((a-lam*b)%m==0 for a,b in zip(w[::-1][:q],w[:q]))
    assert all((a+lam*b)%m==0 for a,b in zip(w[::-1][q:],w[q:]))
    print('endpoint identities and direct acceptance',m,2*q,flush=True)
    if q==10:
        out=filter_search(w,lam,m,2*q)
        assert set(out)=={2*q} and (x,y) in out[2*q]
        print('direct exhaustive',m,q,{k:len(v) for k,v in out.items()},flush=True)
    return x,y

if __name__=='__main__':
    u,v=pairs(10)[0]
    for i in range(4): u,v=example(len(u),u,v,5,2)
