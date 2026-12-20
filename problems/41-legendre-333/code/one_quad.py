"""The quadratic trace fields for the order-four primes."""
from functools import cache
from pathlib import Path
from quartic import prime

if not __debug__:
    raise SystemExit('Assertions required.')

def prepare(p):
    d=next(i for i in range(2,p)if pow(i,(p-1)//2,p)==p-1)
    def add(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def neg(x):return ((-x[0])%p,(-x[1])%p)
    def mul(x,y):return ((x[0]*y[0]+d*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def power(x,n):
        v=(1,0)
        while n:
            if n&1:v=mul(v,x)
            x=mul(x,x);n//=2
        return v
    def trace(s,n):
        u,v=(2,0),s
        for b in bin(n)[2:]:
            z=add(mul(u,v),neg(s))
            if b=='1':u,v=z,add(mul(v,v),(-2,0))
            else:u,v=add(mul(u,u),(-2,0)),z
        return u
    return (d,add,neg,mul,power,trace)


@cache
def parameters(p):
    assert (p*p+1)%37==0
    prime(p)
    d,add,neg,mul,power,trace=prepare(p)
    w=next(y for j in range(1,p)if (y:=power((j,1),(p*p-1)//3))!=(1,0))
    for j in range(p):
        x=(j,1)
        if power(add(mul(x,x),(-4,0)),(p*p-1)//2)!=(p-1,0):continue
        s=trace(x,(p*p+1)//37)
        if s!=(2,0):break
    assert s!=(2,0) and trace(s,37)==(2,0)
    assert w!=(1,0) and power(w,3)==(1,0)
    return d,s,w


@cache
def cubic(p):
    d,s,w=parameters(p)
    _,add,neg,mul,power,trace=prepare(p)
    logs=[]
    per=[(0,0)]*6
    for j in range(18):
        per[j%6]=add(per[j%6],s)
        t=power(s,(p*p-1)//3)
        logs.append(((1,0),w,mul(w,w)).index(t))
        s=add(mul(s,s),(-2,0))
    assert all(power(per[j],p)==per[(j+3)%6]for j in range(6))
    return per,logs


def locations(p,t):
    per,_=cubic(p)
    return [j for j in range(3)
            if all((t[0]*(i==0)+sum(t[k+1]*per[(k+j)%6][i] for k in range(6)))%p==0
                   for i in (0,1))]


@cache
def raw19(p):
    d,s,w=parameters(p)
    _,add,neg,mul,power,tr=prepare(p)
    zero,one=(0,0),(1,0)
    E=[one]+[zero]*18
    def times(a,b):
        v=[zero]*19
        for i,t in enumerate(a):
            if t==zero:continue
            for j,r in enumerate(b):
                if r!=zero:
                    k=(i+j)%19
                    v[k]=add(v[k],mul(t,r))
        return v
    def pw(x,k):
        v=E
        for i in bin(k)[2:]:
            v=times(v,v)
            if i=='1':v=times(v,x)
        return v
    def bucket(v):
        f=g=E
        for i in range(18,0,-1):
            f=times(f,v[i])
            g=times(g,f)
        return g
    e=next(i for i in range(1,19)if pow(p,2*i,19)==1)
    result=[]
    for y in (15,17):
        v=[E]*19
        for j in range(18):
            c=tr(s,1<<j)
            for b in (-1,1):
                u=power(w,b%3)
                t=[one,neg(mul(c,u)),mul(u,u)]+[zero]*16
                k=b*pow(y,-j,19)%19
                v[k]=times(t,v[k])
        x=bucket(v)
        a=bucket([E]+[[x[i*j%19]for i in range(19)]for j in range(1,19)])
        u=pw(a,(p**(2*e)-1)//19)
        # Reduction modulo Phi_19 gives precisely T^j.
        t=next(j for j in range(19)
               if all(add(z,(-1,0)if i==j else zero)==u[(j+1)%19]for i,z in enumerate(u)))
        result.append(t)
    return tuple(result)


def label(p):
    d,s,w=parameters(p)
    return ' '.join(map(str,[p,d,*s,*w,*raw19(p)]))+'\n'


def normalized(p):
    e=next(i for i in range(1,19)if pow(p,2*i,19)==1)
    return tuple(x*pow(e,-1,19)%19 for x in raw19(p))
