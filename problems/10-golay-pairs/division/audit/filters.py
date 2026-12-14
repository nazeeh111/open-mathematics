"""Probe the reciprocal condition against exact binary rows, including a composite modulus."""
from finite import *

def conv(x,y):
    c=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y): c[i+j]+=a*b
    return tuple(c)

def accepts(x,y,w,lam,m):
    return all((u-lam*v)%m==0 for u,v in zip(conv(x,w[::-1]),conv(y,w)))

def filter_search(w,lam,m,limit):
    # Literal filter convolution via the determinant primitive, without a length-2m seed.
    return det_search(scale(w,lam),w[::-1],limit,m)

def fit(x,y,lam,m):
    w0=(x[0]+lam*y[-1])%m
    w=tuple((a+lam*b)*pow(w0,-1,m)%m for a,b in zip(x,y[::-1]))
    assert accepts(x,y,w,lam,m)
    return w

def test():
    f10=pairs(10)
    # Reduced W can be recovered from the length-10 equations by trying degrees 0..9.
    # Here instead infer filter classes by the exact residual ratio in the polynomial ring.
    classes={frozenset((x,y) for x,y in f10 if accepts(x,y,fit(a,b,2,5),2,5)) for a,b in f10}
    assert len(classes)==32 and {len(c) for c in classes}=={4}
    print('p=5, distinct accepted length-10 classes',len(classes))
    for a,b in pairs(20):
        w=fit(a,b,2,5)
        if not any(accepts(x,y,w,2,5) for x,y in f10):
            out=filter_search(w,2,5,20)
            assert (a,b) in out[20] and 10 not in out
            print('p=5 longer only',a,b,w,{i:len(v) for i,v in out.items()})
            break
    # Form length-100 F explicitly. No assertion of an accepted length-50 word.
    a,b=f10[0]
    s,t=f10[-1]
    u=tuple((i-l)//2 for i,l in zip(a,b[::-1]))
    v=tuple((i+l)//2 for i,l in zip(b,a[::-1]))
    x=tuple(r*i-q*j for r,q in zip(s,t) for i,j in zip(u,v[::-1]))
    y=tuple(r*i+q*j for r,q in zip(s,t) for i,j in zip(v,u[::-1]))
    assert len(x)==100 and set(x+y)==set(signs) and golay(x,y)
    w=fit(x,y,7,25)
    h=filter_search(w,7,25,100)
    assert (x,y) in h[100]
    # Check a non-field cancellation equivalence by a second, independently formed equation.
    assert h==det_search(x,y,100,25)
    print('m=25 length-100 filter',w[0],w[-1],{i:len(v) for i,v in h.items()})
    for i in range(100):
        t=x[:i]+(-x[i],)+x[i+1:]
        assert not accepts(t,y,w,7,25)

if __name__=='__main__': test()
