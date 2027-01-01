"""Independent check of possible traces using exact rectangular differences."""
from math import gcd,isqrt
from functools import lru_cache
from collections import Counter
if not __debug__:raise RuntimeError()
@lru_cache(None)
def roots(p,n):
    assert (p-1)%n==0 and all(p%i for i in range(2,isqrt(p)+1))
    z=next(i for i in range(2,p)if pow(i,n,p)==1 and pow(i,n//3,p)!=1 and pow(i,n//37,p)!=1)
    return [pow(z,i,p)for i in range(n)]
def solve(p,g,u,t):
    z=roots(p,333)
    H=10+111*(g%3);C=111*int(g==3)
    def move(x):return (x*H+C)%333
    v={}
    inv=pow(333,-1,p)
    for i in range(1,333):
        if i in v or gcd(i,333)!=1:continue
        j=i*H%333;k=j*H%333
        def values(e):
            w=u
            a=[]
            for _ in range(3):
                a.append(sum(y*z[x*e%333]for x,y in w)%p)
                w=[(move(x),y)for x,y in w]
            assert w==u
            return a
        a=values(i);b=values(-i)
        rows=[[(b[s]-b[0])%p,(a[s]-a[0])%p,(a[0]*b[0]-a[s]*b[s])%p]for s in (1,2)]
        # Gaussian elimination for the two common summands.
        for l in range(2):
            h=next((k for k in range(l,2)if rows[k][l]),None)
            if h is None:return None
            rows[l],rows[h]=rows[h],rows[l]
            rows[l]=[q*pow(rows[l][l],-1,p)%p for q in rows[l]]
            rows[1-l]=[(x-rows[1-l][l]*y)%p for x,y in zip(rows[1-l],rows[l])]
        for l,f in enumerate((i,j,k)):
            v[f]=(a[l]+rows[0][2])*z[-l*i*C%333]%p
            v[333-f]=(b[l]+rows[1][2])*z[l*i*C%333]%p
            assert v[f]*v[333-f]%p==v[i]*v[333-i]%p
    assert len(v)==216
    if sum(v[i]*v[333-i]for i in v)%p!=t%p:return ('trace',)
    # Multiplication by (1-z^111)(1-z^9) kills every lower order.
    f=[(i,k*(1-z[111*i%333])*(1-z[9*i%333])*inv%p)for i,k in v.items()]
    for j in range(333):
        r=sum(k*z[-i*j%333]for i,k in f)%p
        if min(r,p-r)>2:return ('difference',j,min(r,p-r))
    # The difference of the two signs 111 steps apart, divided by two,
    # takes only the values -1,0,1. A difference of two such values
    # between any two columns has absolute value at most two.
    for row in range(9):
        vals=[sum(a*(1-z[111*i%333])*z[-i*j%333]*inv for i,a in v.items())%p for j in range(row,333,9)]
        for j in range(37):
            t0=(vals[j]-vals[0])%p
            if min(t0,p-t0)>2:return ('row',row,j,t0)
        shifted=[((q-vals[0]+p//2)%p)-p//2 for q in vals]
        if max(shifted)-min(shifted)>2:return ('span',row)
    return ('unresolved',)

def terminal(r):
    g,k,t,*raw=r
    u=list(zip(raw[::2],raw[1::2]))
    assert len(u)==k and len(raw)==2*k and all(0<=i<333 and abs(y)==1 for i,y in u)
    def act(i):return (i*(10+111*(g%3))+111*int(g==3))%333
    sites=set()
    projected=[0]*111
    for i,x in u:
        fiber={i,act(i),act(act(i))}
        assert len(fiber)==3 and not sites&fiber
        sites.update(fiber)
        projected[i%111]+=x
    assert all(projected[i]==projected[10*i%111]for i in range(111))
    result=solve(1999,g,u,t)
    assert result and result[0]in ('difference','row')
    return result

if __name__=='__main__':
    from audit import read
    print(Counter(terminal(r)[0]for r in read()['remaining']))
