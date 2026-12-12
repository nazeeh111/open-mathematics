"""Replay the resultant identities in the residue paper on finite families.

The physical positions determine the coefficient lists. The small
Sylvester determinant is evaluated by subset expansion in characteristic
two, without using either of the closed formulas from the proofs.
"""
from collections import Counter
from functools import reduce
from residue_checks import product, incidence

if not __debug__:
    raise RuntimeError("verification requires assertions enabled")


def mul(*args):
    return reduce(product,args,1)


def power(x,n):
    return mul(*([x]*n))


def reverse(x,w):
    assert 0<=x<1<<w
    return int(f'{x:0{w}b}'[::-1],2)


def resultant(a,b):
    r=len(a)-1
    rows=[]
    for f in a,b:
        for shift in range(r):
            rows.append([0]*shift+f+[0]*(r-1-shift))
    by_mask={0:1}
    for row in rows:
        new={}
        for mask,value in by_mask.items():
            for i,c in enumerate(row):
                u=mask|(1<<i)
                if c and mask!=u:
                    new[u]=new.get(u,0)^product(c,value)
        by_mask=new
    return by_mask.get((1<<(2*r))-1,0)


def arrays(d,t,h,c):
    r=d//2
    m=d*h+c
    k=2*h+int(d==7 and t==3 and abs(c)==2)
    fixed=[]
    sites=[]
    base=[0]*(r+1)
    for s in range(2*m):
        for j in range(r+1):
            i,e=divmod(s-t*(j-r)-c-r,d)
            if not e:
                assert 0<=i<=k
                if j==r:
                    fixed.append(s)
                else:
                    sites.append(s)
                    base[j]|=1<<i
    assert len(fixed)==2*h
    for mask in range(1<<h):
        x=base[:]
        x[r]=mask|(reverse(mask^((1<<h)-1),h)<<h)
        s=sorted(sites+[w for i,w in enumerate(fixed) if (x[r]>>i)&1])
        assert len(s)==m and len(set(s+[2*m-1-u for u in s]))==2*m
        yield k,x,s


def family(d,t,h,c):
    K=2*h
    H=(1<<K)-1
    A=(H<<1)|1 if c>0 else H^1
    for k,X,s in arrays(d,t,h,c):
        Y=[reverse(v,k+1) for v in X[::-1]]
        R=resultant(X,Y)
        D=X[-1]
        C=H^D
        W=product(D,C)
        m=len(s)
        r=d//2
        assert R==reverse(R,2*r*k+1)
        if d==5:
            assert X==[H<<1,A if c else H,D]
            if c:
                assert R==(power(power(H,2)^W,2)<<2)^(mul(A,A,W)<<1)
            else:
                assert R==(power(D,4)<<2)^mul(14,D,power(H,3))^(power(H,4)<<1)
            assert bool(R)==(m!=6)
        else:
            assert R
            if (t,abs(c))==(2,1):
                assert X==[H<<1,A,H,D]
                assert R==(mul(power(H,4),power(C^(D<<1),2))<<2)^(
                    mul(W,power(power(A,2)^(W<<1),2))<<1)
            elif (t,abs(c))==(3,2):
                assert X==[A<<1,H<<1,A,D]
                assert R==(mul(power(A,4),H,H)<<4)^(
                    mul(W,power(power(H,2)^W,2))<<6)
            else:
                assert X==[H<<1,H<<1,A,D]
        if m%2:
            assert not incidence(s)
        yield 1


def check():
    counts=Counter()
    for h in range(1,9):
        for c in (-1,0,1):
            if 5*h+c>=5:
                counts['modulo_five']+=sum(family(5,2,h,c))
    for h in range(1,7):
        for t,e in [(2,1),(3,1),(3,2)]:
            for c in (-e,e):
                m=7*h+c
                if m>=7 and m%2:
                    counts['modulo_seven']+=sum(family(7,t,h,c))
    sites=[0,2,3,5,7,10,12,14,16,17,19,21,24]
    assert any(s==sites and m[-1]==5 for k,m,s in arrays(7,2,2,-1))
    edges=Counter()
    degrees=Counter()
    for d in [3,6,12,18]:
        for i in sites:
            if i+d in sites:
                edges[d]+=1
                degrees[i]+=1
                degrees[i+d]+=1
    assert degrees==Counter({i:2 for i in sites})
    assert sum(edges.values())%2==1
    print(dict(counts))
    print(dict(edges))


if __name__=='__main__':
    check()
