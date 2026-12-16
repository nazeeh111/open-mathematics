from tests import *
# Since all correlations are invariant under whole-row negation, the
# first sign of each row is fixed to + and the pair count multiplied by 4.
def row(mask,n):
    return tuple(-1 if mask >> i & 1 else 1 for i in range(n))
def corr_mask(mask,n):
    return tuple(n-t-2*(((mask^(mask>>t))&((1<<(n-t))-1)).bit_count()) for t in range(1,n))
def run(n):
    modulus=n//2 if n%4==2 else n
    index=defaultdict(list)
    for mask in range(0,1<<n,2):
        index[tuple(t%modulus for t in corr_mask(mask,n))].append(mask)
    exact=sparse=0
    for key,left in index.items():
        right=index.get(tuple((-t)%modulus for t in key),())
        for i in left:
            for j in right:
                x,y=row(i,n),row(j,n)
                lags=lagpair(x,y)
                assert all(t%n==0 for t in lags)
                nonzero=[k for k,c in enumerate(lags,1) if c]
                if not nonzero:
                    exact+=4
                    continue
                assert n==2 or n%4==0
                d,=nonzero
                assert n%(2*d)==0 and abs(lags[d-1])==n
                eps=lags[d-1]//n
                def quotient(x):
                    s=tuple(c if (i//d)%2==0 else 0 for i,c in enumerate(x))
                    assert x==tuple(a+eps*b for a,b in zip(s,(0,)*d+s))
                    return s,tuple(c for c in s if c)
                sx,px=quotient(x)
                sy,py=quotient(y)
                assert not any(lagpair(sx,sy))
                assert not any(lagpair(px,py))
                sparse+=4
    print('n',n,'modulus',modulus,'exact',exact,'sparse',sparse,flush=True)
for n in range(1,19):
    run(n)
