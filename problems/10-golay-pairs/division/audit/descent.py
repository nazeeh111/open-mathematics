"""Independently enumerate arrays by signed vector lags and apply the claimed descent."""
from finite import arrays, pairs, golay, signs, scale, add, Counter
from filters import conv
from math import gcd

def trim(v):
    w=list(v)
    while w and not w[-1]: w.pop()
    return tuple(w)

def monic_gcd(a,b):
    while b:
        while len(a)>=len(b):
            a=trim(add(scale(a,b[-1]),(0,)*(len(a)-len(b))+scale(b,-a[-1])))
            if a: a=tuple(x//gcd(*a) for x in a)
        a,b=b,a
    assert abs(a[-1])==1
    return scale(a,a[-1])

def div(a,h):
    q=[0]*(len(a)-len(h)+1)
    assert abs(h[-1])==1
    while a:
        i=len(a)-len(h)
        assert i>=0
        q[i]=h[-1]*a[-1]
        a=trim(add(a,(0,)*i+scale(h,-q[i])))
    return tuple(q)

def convert(a,b,c,d):
    h=monic_gcd(a,c)
    p,q=div(a,h),div(c,h)
    j=div(b[::-1],q)
    assert conv(j,p)==scale(d[::-1],-1)
    e=tuple((u+v)//2 for u,v in zip(h,j,strict=True))
    g=tuple((u-v)//2 for u,v in zip(h,j,strict=True))
    x=add(conv(e,p),conv(g,q))
    y=add(conv(g,p[::-1]),scale(conv(e,q[::-1]),-1))
    assert len(x)==len(a)==len(y) and set(x+y)<=set(signs) and golay(x,y)
    return sum(bool(v) for v in h),sum(bool(v) for v in p)

if __name__=='__main__':
    for k in range(1,9):
        arr=arrays(k)
        assert bool(arr)==bool(pairs(k))
        print('arrays',k,len(arr),dict(Counter(convert(*r) for r in arr)),flush=True)
