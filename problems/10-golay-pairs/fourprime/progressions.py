"""Symbolic parity certificates for the eight arithmetic progressions.

In a point (a,s,b), the represented site is 4*a*q + 4*s*h + b.
A point can be used in two different formal ways when q=2*h.
Verifying the identity before identifying such points suffices.
"""
from collections import Counter
if not __debug__:
    raise RuntimeError("do not disable assertions")

# Each progression has residue r and step four. After removing the
# residue and dividing by four, its indices run from a*q+u to b*q+v-1.
V = [(0,0,0,1,1), (0,2,1,3,1), (1,1,0,1,1), (1,2,0,2,1),
     (3,0,0,1,0), (3,2,0,3,0)]
U = [(1,1,1,2,0), (1,3,1,4,1), (2,1,0,2,0), (2,3,1,4,1)]
CENTRES = [(0,1), (1,-1), (1,1), (2,-1), (2,1), (3,-1)]
PROOF = {
    (0,0): (0x00e00, 0x00018, 0x06e00, 0x006c0, 0x04000, 0x002e0),
    (0,3): (0x00e00, 0x00009, 0x06e00, 0x0060c, 0x04000, 0x002c2),
    (1,1): (0x00e00, 0x00090, 0x00800, 0x006c0, 0x00400, 0x00268),
    (1,2): (0x0ee00, 0x00018, 0x08e00, 0x006c0, 0x04000, 0x000a8),
    (2,0): (0x01400, 0x00000, 0x04e00, 0x00000, 0x00000, 0x00280),
    (2,3): (0x16c00, 0x00000, 0x62000, 0x00000, 0x00000, 0x002e8),
    (3,1): (0x01400, 0x00000, 0x00a00, 0x00000, 0x04400, 0x00280),
    (3,2): (0x01400, 0x00000, 0x02800, 0x00000, 0x08800, 0x00280),
}


def endpoints(blocks):
    # Nonzero differences C(e)-C(e+4), as integers.
    for r,a,u,b,v in blocks:
        yield a, 4*u+r-4, -1
        yield b, 4*v+r-4, 1


def member(blocks, point):
    # Valid for 4 <= h <= q-5. Every test is strictly inside a
    # 4q-block, away from the exceptional first four positions.
    a,s,b = point
    assert -12 <= b <= 14 and s in (-1,1)
    k = a if s==1 else a-1
    return any(r==b%4 and lo<=k<hi for r,lo,_,hi,_ in blocks)


def difference(a,s,b):
    # Subtract the parity equations at d+4 from those at d.
    assert (a,s) in CENTRES and -10<=b<=8
    terms=Counter()
    delta=0
    for blocks in (U,V):
        for k,c,sign in endpoints(blocks):
            assert -4<=c<=2
            left=(k-a,-s,c-b)
            right=(k+a,s,c+b+4)
            if member(blocks,left):
                terms[left]+=1
                delta+=sign
            if member(blocks,right):
                terms[right]+=1
    assert delta%2==0
    terms['constant']=delta//2%2
    return terms


def symbolic():
    bulk={(k,r) for blocks in (U,V) for r,a,_,b,_ in blocks for k in range(a,b)}
    assert set(PROOF)==bulk and len(bulk)==8
    for (k,r),masks in PROOF.items():
        assert len(masks)==len(CENTRES)
        data=Counter()
        for (a,s),mask in zip(CENTRES,masks):
            assert 0<=mask<1<<19
            for i in range(19):
                if (mask>>i)&1:
                    data.update(difference(a,s,i-10))
        assert {v for v,x in data.items() if x%2}=={(k,1,r),(k,1,r+8)}
    print("All eight symbolic lag-eight relations hold.")


def masks(q):
    p=4*q+1
    n=4*p
    J=(1<<p)-1
    W=sum(1<<i for i in range(1,p,2))
    S=((1<<n)-1)//5 ^ W*(((1<<n)-1)//J)
    T=J | ((1+(1<<(p-1)))<<p) | ((J^1^(1<<(p-1)))<<(2*p))
    def expand(blocks):
        return {4*i+r for r,a,u,b,v in blocks for i in range(a*q+u,b*q+v)}
    u,v=expand(U),expand(V)
    assert sum(1<<i for i in u)==S&~T
    assert sum(1<<i for i in v)==S&T
    assert not u&v and len(u|v)==2*p
    return n,S,T,u,v


def small(q):
    # Independently eliminate sign parity for all positive ordinary lags.
    n,s,t,u,v=masks(q)
    if q==1:
        x,y=0x95c10,0xb996
        assert s==((1<<n)-1)^x^y
        assert t==((1<<n)-1)^x^int(f'{y:020b}'[::-1],2)
        for d in range(1,n):
            assert not sum((-1)**(((w>>i)^(w>>(i+d)))&1)
                           for i in range(n-d) for w in (x,y))
        return
    basis={}
    def reduce(row):
        while row and row.bit_length() in basis:
            row^=basis[row.bit_length()]
        return row
    for d in range(1,n):
        edges=[(i,i+d) for group in (u,v) for i in group if i+d in group]
        assert len(edges)%2==0
        row=len(edges)//2%2
        for i,j in edges:
            row^=(2<<i)|(2<<j)
        z=reduce(row)
        assert z!=1
        if z:
            basis[z.bit_length()]=z
        if d==4:
            four=edges
    assert len(basis)==8*q-1 and len(four)==8*q-8
    for i,j in four:
        assert reduce(1^(2<<i)^(2<<j))==0


if __name__=='__main__':
    symbolic()
    for q in range(1,15):
        small(q)
    print("Length 20 passes, and lag four excludes each of q = 2 through 14.")
