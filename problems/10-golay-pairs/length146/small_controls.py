"""Exhaust every fold and verify the 37-bit argument at small binary Golay lengths."""
from crt73 import product, remainder, inverse, star
from folded_lift import folded, direct_small
from fold_signs import decide


def positive_control(p):
    n=2*p
    full=(1<<n)-1
    mask=(1<<p)-1
    k=1+(1<<p)
    k2=1+(1<<(2*p))
    k3=product(k,k2)
    top=1<<(2*p-1)
    pairs=set()
    cubic=nonunits=0
    for seed in range(1<<(p//2)):
        d=folded(p,seed)
        if inverse(d,k) is None:
            nonunits+=1
            continue
        low=1|((star((~d^1)&((1<<(p//2))-1),p//2))<<(p//2+1))
        base=low|((low^d)<<p)
        for bits in range(1<<(p//2)):
            a=0
            for i in range(1,p//2+1):
                if bits>>(i-1)&1:a|=(1<<i)|(1<<(p-1-i))
            s=base^product(a,k)
            t=remainder(product(inverse(s,full),top),full)
            if not t&1:t^=full
            f=product(s,t)^product(full,s&t)^top
            assert f==star(f,4*p-1) and remainder(f,k2)==0
            res=remainder(f,k3)
            hi=(res>>(2*p))&mask
            assert hi>>(p-1)==(p//2)%2
            compressed=hi&((1<<(p//2))-1)
            assert (compressed==0)==(res==0)
            if not compressed:cubic+=1
            if f==0:pairs.add((seed,s,t))
    assert {(s,t) for _,s,t in pairs}==set(direct_small(p))
    witnesses=0
    for seed,s,t in pairs:
        state,_,rows=decide(p,seed,s,t)
        if state=='sat':
            x,y=rows
            a=[1-2*(x>>i&1) for i in range(n)]
            b=[1-2*(y>>i&1) for i in range(n)]
            assert all(sum(a[i]*a[i+j]+b[i]*b[i+j] for i in range(n-j))==0 for j in range(1,n))
            witnesses+=1
    assert nonunits and witnesses
    print(p,nonunits,cubic,len(pairs),witnesses)

if __name__=='__main__':
    for p in (5,13):positive_control(p)
