"""Exclude H12-invariant correlations on the length-37 margins."""
from collections import Counter
from itertools import product
from four import determinant

if not __debug__:
    raise SystemExit('Disable Python optimization.')

H=[{pow(2,k+3*j,37)for j in range(12)}for k in range(3)]
assert set.union(*H)==set(range(1,37))
index={j:i for i,L in enumerate(H)for j in L}
index[0]=3


def norm(v):
    t=[(v[index[j]]-1)//4 for j in range(37)]
    mat=[[sum(t[(j-k)%37]-t[-k]for k in L)for L in H] for j in [1,2,4]]
    return determinant(mat)


def direct(v):
    # Relative to the cyclic ring. Subtract a common coefficient after
    # multiplication to reduce modulo the cyclotomic polynomial.
    k=[(v[index[j]]-1)//4 for j in range(37)]
    a=[k[i*2%37]for i in range(37)]
    b=[k[i*4%37]for i in range(37)]
    u=[sum(k[i]*a[(j-i)%37]for i in range(37))for j in range(37)]
    return sum(u[i]*(b[-i]-b[1-i]) for i in range(37))


def positive(v):
    e=v[-1]
    # The first and second power sums of |x(z^u)|^2 over u=1,2,4.
    a=37*e-1
    b=37*(e*e+12*sum(t*t for t in v[:3]))-1
    return a*a>12*b


def obstruction(n):
    assert n%37!=0 and n>0
    p=2
    while n>1:
        if p*p>n:p=n
        e=0
        while n%p==0:
            n//=p
            e+=1
        if e%2 and pow(p,9,37)!=1:
            # ord_37(p) even iff it does not divide nine.
            assert 36 in [pow(p,k,37) for k in range(1,37)]
            return p
        p+=1
    return 0


def verify():
    hist=Counter()
    for E in range(37,326,8):
        if (1-E)%12:continue
        for a,b in product(range(-E+2,E+1,4),repeat=2):
            assert (a-1)%4==(b-1)%4==0
            c=(1-E)//12-a-b
            if abs(c)>E or (c-1)%4:continue
            v=[a,b,c,E]
            w=[-18-a,-18-b,-18-c,650-E]
            if not positive(v) or not positive(w):continue
            q,r=norm(v),norm(w)
            if min(q,r)<=0:continue
            assert q==direct(v) and r==direct(w)
            hist[E]+=1
            assert obstruction(q) or obstruction(r),(v,q,r)
    assert hist=={61:30,109:94,157:198,205:336,253:484,301:558}
    print('H12 correlation test',sorted(hist.items()),sum(hist.values()))
    return hist


if __name__=='__main__':
    verify()
