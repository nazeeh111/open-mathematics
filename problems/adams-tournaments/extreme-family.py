"""Explicit examples for the structural part of the proof.
No numerical threshold on cycle counts is asserted.
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def bit(i):
    return 1 << i


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


def mask(k):
    return bit(k)-1


def build(h,k,t,strict):
    assert h%2 and k>=2 and k%2==0 and 0<=t<=7
    a=2*h
    sizes=[1]+[z for i in range(k-1) for z in (3+t*int(i==k//2-1),1)]
    c=sum(sizes)
    assert c==4*k-3+t
    n=4*h+c
    q=(h-1)//2
    s=(c-1)//64 if strict else 0
    e=h//4
    u=q+4
    b0,b1=(a+s-q-i-u for i in (e,h-e))
    assert all(0<i<h for i in (e,u,b0,b1))
    g=[0]*n
    mate=[0]*n

    def circulant(src,dst,offsets):
        assert 0<offsets<=mask(h)
        reverse=sum(bit(-j%h) for j in bits(mask(h)^offsets))
        for i in range(h):
            g[src+i] |= offsets << dst
            if src!=dst:
                g[dst+i] |= reverse << src
                reverse=((reverse<<1)&mask(h))|(reverse>>(h-1))
            offsets=((offsets<<1)&mask(h))|(offsets>>(h-1))

    for j in range(4):
        circulant(j*h,j*h,2*mask(q))
        for i in range(h):
            mate[j*h+i]=(j^2)*h+(-i)%h
    circulant(0,h,mask(e))
    circulant(3*h,2*h,mask(e))
    special=sum(bit((-2*i)%h) for i in range(c-k))
    assert special.bit_count()==c-k<=b0
    while special.bit_count()<b0:
        special |= special+1
    circulant(0,2*h,special)
    circulant(0,3*h,mask(u))
    circulant(h,2*h,mask(u))
    circulant(h,3*h,mask(b1))

    # Omit residue zero of the next larger carousel for even sizes.
    blocks=[]
    first=4*h
    for size in sizes:
        blocks.append(list(range(first,first+size)))
        first+=size
    pivots=[group[0] for group in blocks if len(group)==1]
    extra=[v for group in blocks if len(group)>1 for v in group]
    for group,opposite in zip(blocks,reversed(blocks)):
        size=len(group)
        m=size|1
        for i,v in enumerate(group):
            mate[v]=opposite[(-(i+m-size))%m-(m-size)]
            g[v] |= mask(a)|(mask(n)^mask(group[-1]+1))
            for j,w in enumerate(group):
                if 1<=(j-i)%m<=m//2:
                    g[v] |= bit(w)
    for v in range(a,2*a):
        g[v] |= mask(n)^mask(2*a)

    def flip(x,y):
        assert g[x]&bit(y) and not g[y]&bit(x)
        g[x]^=bit(y)
        g[y]|=bit(x)

    for i,z in enumerate(extra):
        flip(z,i)
        flip(mate[i],mate[z])
        flip(i,mate[i])

    d=[r.bit_count() for r in g]
    assert set(d[:a])=={a+s} and set(d[a:2*a])=={n-1-a-s}
    assert min(d)==a and max(d)==a+c-1
    assert sorted(mate)==list(range(n)) and all(mate[mate[i]]==i for i in range(n))
    if s:
        assert d.count(a)==1 and d.count(a+c-1)==1
    assert g[pivots[-1]]==mask(a)
    assert all((g[v]|bit(v))&mask(a)!=mask(a) for v in range(a))
    gap=n
    for x in pivots:
        for y in range(2*a,n):
            if x==y:
                continue
            i,j=(x,y) if g[x]&bit(y) else (y,x)
            m=d[i]-d[j]
            assert m>=2
            gap=min(gap,m)
            assert (g[i]^g[j]).bit_count()<=2*m+6
    return g,mate,pivots,gap


def verify_small(g,mate,pivots,h):
    n=len(g)
    full=mask(n)
    for i,row in enumerate(g):
        assert not row&bit(i)
        assert all((row>>j^g[j]>>i)&1 for j in range(i))
        assert sum(bit(mate[v]) for v in bits(row))==(full^g[mate[i]]^bit(mate[i]))
    for deleted in (0,bit(pivots[-1])):
        allowed=full^deleted
        for i in bits(allowed):
            for j in bits(allowed&mask(i)):
                pair=bit(i)|bit(j)
                a,b=(i,j) if g[i]&bit(j) else (j,i)
                assert g[a]&~g[b]&allowed&~pair
                todo=pair
                seen=0
                while todo:
                    v=(todo&-todo).bit_length()-1
                    seen |= bit(v)
                    todo=(todo|(g[v]^g[i]))&allowed&~seen
                    if seen|todo==allowed:
                        break
                assert seen|todo==allowed
    print("small",h,len(pivots),n-4*h,"order",n,"pair closures",(n-1)**2)


def kernel(g,h,pivots,strict,gap):
    # Check S*q, S*v and S^2*q with integer arithmetic. Group columns
    # by equal values of S*q.
    n=len(g)
    c=n-4*h
    A=mask(2*h)
    B=A<<(2*h)
    V=mask(h)|(mask(h)<<(2*h))
    q=[-1]*(2*h)+[1]*(2*h)+[0]*c
    v=[1 if V&bit(i) else -1 if i<4*h else 0 for i in range(n)]
    sq=[2*((x&B).bit_count()-(x&A).bit_count())+q[i] for i,x in enumerate(g)]
    sv=[2*((x&V).bit_count()-(x&((A|B)^V)).bit_count())+v[i] for i,x in enumerate(g)]
    cat={}
    for j,a in enumerate(sq):
        cat[a]=cat.get(a,0)|bit(j)
    total=sum(sq)
    ssq=[sum(2*b*(x&m).bit_count() for b,m in cat.items())-total+sq[i]
         for i,x in enumerate(g)]
    eq=max(abs(4*sq[i]-n*v[i]) for i in range(4*h))
    ev=max(abs(4*sv[i]+n*q[i]) for i in range(n))
    e2=max(abs(16*ssq[i]+n*n*q[i]) for i in range(n))
    assert max(eq,ev)<=8*c and e2<=64*n*c
    print("matrix",n,"k",len(pivots),"c",c,"strict",int(strict),
          "gap",gap,"errors",eq,ev,e2)


if __name__=="__main__":
    for t in range(8):
        h,k=41,4
        g,mate,pivots,gap=build(h,k,t,False)
        verify_small(g,mate,pivots,h)
    for h,k,t in ((401,20,3),(1025,64,4),(2051,80,5),(4099,68,7)):
        for strict in (False,True):
            g,mate,pivots,gap=build(h,k,t,strict)
            kernel(g,h,pivots,strict,gap)
