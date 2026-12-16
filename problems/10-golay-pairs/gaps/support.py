"""Check small binary instances through the two supports independently."""
from itertools import product
from collections import defaultdict

def ones(n):
    return (1<<n)-1

def reverse(a,n):
    return int(f'{a:0{n}b}'[::-1],2)

def pmul(a,b):
    acc=0
    while b:
        acc ^= a<<((b&-b).bit_length()-1)
        b &= b-1
    return acc

def unmask(a):
    while a:
        yield (a&-a).bit_length()-1
        a &= a-1

def shape(m,y):
    return ones(m-y) | (ones(y)<<m)

def expected(m,y):
    assert y%2 and (m-1)%(4*y)==0
    c0,c1=0,0
    for h in unmask(shape(m,y)):
        j,i=divmod(h,y)
        if i==0:
            color=(j%4==3 or h==m+y-1)
        else:
            color=((i+j//2)%2==1)
        if color:
            c1 |= 1<<h
        else:
            c0 |= 1<<h
    return c0,c1

def autocorrelation(x):
    return tuple(sum(a*b for a,b in zip(x,x[h:])) for h in range(1,len(x)))

def check_original(x,y):
    n=len(x)
    m=n//2
    assert x[0]==y[0]==1
    assert all(a+b==0 for a,b in zip(autocorrelation(x),autocorrelation(y),strict=True))
    s=sum((a==b)<<i for i,(a,b) in enumerate(zip(x,y,strict=True)))
    t=sum((a==b)<<i for i,(a,b) in enumerate(zip(x,reversed(y),strict=True)))
    assert s^reverse(s,n)==ones(n)
    assert t^reverse(t,n)==ones(n)
    if (s&~(s<<1)).bit_count()!=2:
        return None
    z=next(r for r in range(1,m) if s==shape(m,r))
    assert z%2 and (m-1)%(4*z)==0
    D=[(a+b)//2 for a,b in zip(x,y,strict=True)]
    E=[(a-b)//2 for a,b in zip(reversed(x),reversed(y),strict=True)]
    P=[(a-b)//2 for a,b in zip(D,E,strict=True)]
    Q=[(a+b)//2 for a,b in zip(D,E,strict=True)]
    C0=sum((i!=0)<<j for j,i in enumerate(P))
    C1=sum((i!=0)<<j for j,i in enumerate(Q))
    assert C0==s&t and C1==(s^C0)
    assert t==C0^reverse(C1,n)
    assert pmul(s,t)==pmul(ones(n),C0)^(1<<(n-1))
    assert {C0,C1}==set(expected(m,z))
    assert all(a+b==0 for a,b in zip(autocorrelation(P),autocorrelation(Q),strict=True))
    for d in range(1,n+1):
        assert sum(sum(V[j::d])**2 for V in [P,Q] for j in range(d))==m
    return z

def small_golay():
    for m in [1,3,5]:
        words=defaultdict(list)
        for tail in product([1,-1],repeat=2*m-1):
            seq=(1,)+tail
            words[autocorrelation(seq)].append(seq)
        total,cases=0,0
        example=None
        for a,xs in words.items():
            for x,y in product(xs,words.get(tuple(-c for c in a),())):
                total+=1
                if check_original(x,y):
                    cases+=1
                    if not example:
                        example=tuple(''.join('+' if i>0 else '-' for i in v) for v in (x,y))
        print("Length",2*m,"normalized ordered pairs",total,"two runs",cases,"example",example)

def check_masks(max_m):
    checked=0
    for m in range(3,max_m+1,2):
        n=2*m
        mirrors=[b | ((ones(m)^reverse(b,m))<<m) for b in range(1<<m)]
        hits=[]
        for y in range(1,m):
            s=shape(m,y)
            expected_hits=set(expected(m,y)) if y%2 and (m-1)%(4*y)==0 else set()
            actual=set()
            for t in mirrors:
                checked+=1
                p=s&t
                q=s^p
                for h in range(1,m+y):
                    if ((p&(p>>h)).bit_count()+(q&(q>>h)).bit_count())%2:
                        break
                else:
                    assert t==p^reverse(q,n)
                    assert pmul(s,t)==pmul(ones(n),p)^(1<<(n-1))
                    actual.add(p)
            assert actual==expected_hits,(m,y,actual,expected_hits)
            if actual:
                hits.append(y)
        print("m",m,"admissible gaps modulo two",hits)
    print("Tests of mirrored masks",checked)

def check_signs(m,y):
    p,q=expected(m,y)
    n=2*m
    hits=0
    example=None
    for signs in product([1,-1],repeat=m-1):
        P=[0]*n
        Q=[0]*n
        for a,i in zip((1,)+signs,unmask(p|q),strict=True):
            (P if (p>>i)&1 else Q)[i]=a
        for h in range(1,m+y):
            if sum(P[i]*P[i+h]+Q[i]*Q[i+h] for i in range(m+y-h)):
                break
        else:
            D=[a+b for a,b in zip(P,Q,strict=True)]
            E=[b-a for a,b in zip(P,Q,strict=True)][::-1]
            X=[a+b for a,b in zip(D,E,strict=True)]
            Y=[a-b for a,b in zip(D,E,strict=True)]
            assert check_original(X,Y)==y
            if not example:
                example=tuple(''.join('+' if i>0 else '-' for i in v) for v in (X,Y))
            hits+=1
    print("m",m,"gap",y,"with fixed color and first sign",hits,"example",example)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("run with assertions enabled")
    small_golay()
    check_masks(17)
    check_signs(13,1)
    check_signs(13,3)
