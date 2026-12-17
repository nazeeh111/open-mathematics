"""Small exact controls for the original lag equations and the ring section."""
from collections import defaultdict
from verify import mul, rem, inverse, perm


def lag_control():
    # A negative sign is a 1-bit. Fix the initial sign in each row.
    n,m,c=10,5,2
    def lags(a):
        return tuple(n-j-2*((a^(a>>j))&((1<<(n-j))-1)).bit_count()
                     for j in range(1,n))
    index=defaultdict(list)
    for a in range(0,1<<n,2):
        index[lags(a)].append(a)
    count=0
    J,K=(1<<n)-1,(1<<m)+1
    def difference(a):
        f=perm(rem(a,K),m,1,-c)
        return f^perm(f,m,-1)
    for v,rows in index.items():
        for x in rows:
            for y in index.get(tuple(-t for t in v),[]):
                s=J^x^y
                t=J^x^perm(y,n,-1,-1)
                assert all(a^perm(a,n,-1,-1)==J for a in [s,t])
                assert mul(s,t)^mul(s&t,J)==1<<(n-1)
                d,e=(perm(rem(a,K),m,1,-c) for a in (s,t))
                assert d^e==difference(x)==difference(y)
                assert d==perm(d,m,-1) and e==perm(e,m,-1) and rem(mul(d,e),K)==1
                count+=1
    assert count>0
    print('n=10 ordered complementary pairs with first signs +1',count)


def all_lifts(m):
    n,c=2*m,m//2
    K,J,t=(1<<m)+1,(1<<n)-1,1<<(n-1)
    K2,K3=mul(K,K),mul(K,mul(K,K))
    L=(1<<(c+1))-2
    def normalize(s):
        return s if s&1 else s^J
    def symmetric(i):
        return (i<<1)^perm(i<<1,m,-1)
    def section(d,v):
        z=sum(((d>>i)&1)<<((m+1)*i%n) for i in range(m))
        return normalize(rem(mul(z,1^mul(K,v))<<c,K2))
    observed=set()
    for low in range(1,1<<m,2):
        s=low|((perm(low,m,-1,-1)^((1<<m)-1))<<m)
        inv=inverse(s,J)
        if inv is not None: observed.add((s,normalize(rem(inv<<(n-1),J))))
    generated=set()
    ordinary=0
    for i in range(1<<c):
        d=symmetric(i)^1
        e=inverse(d,K)
        if e is None: continue
        residual=[]
        for j in range(1<<c):
            u=symmetric(j)
            s=section(d,u^L)
            w=section(e,u^perm(L,m,-1))
            generated.add((s,w))
            F=mul(s,w)^mul(J,s&w)^t
            assert rem(F,K2)==0
            projection=rem(F&J,K)
            assert projection>>(m-1)==c%2
            assert perm(projection,m,-1,-2)==projection
            assert bool(rem(F,K3))==bool(projection)
            ordinary+=int(F==0)
            residual.append(rem(F,K3))
            if j:
                b=j&-j
                assert residual[j]==residual[j^b]^residual[b]^residual[0]
        assert len(set(section(d,symmetric(j)^L) for j in range(1<<c)))==1<<c
    assert observed==generated
    print('m',m,'normalized modular pairs',len(observed),'ordinary survivors',ordinary)


if __name__=='__main__':
    lag_control()
    for m in (3,5,7,9,11): all_lifts(m)
