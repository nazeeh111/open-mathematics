"""Integer verification of the four-row policy and the reward integral."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial
if not __debug__:
    raise SystemExit("enable assertions")
root=Path(__file__).resolve().parent
T=360
U=10**7
D=10**48
R=range(4)
z=list(map(int,(root/'rates.txt').read_text().split()))
rates=[tuple(z[i::T]) for i in range(T)]
assert len(z)==4*T and U//2000<min(z) and max(z)<22*U
assert all(0<a<b<c<d for a,b,c,d in rates)
assert all(x>=y for r,s in zip(rates,rates[1:]) for x,y in zip(r,s))
assert 2*Q(44,T)**24/factorial(24)+Q(1,D) < Q(1,10**42)
def matrices(rate):
    # S, J by Taylor terms through degree 23, with a common denominator.
    div=U*T
    common=div**23*factorial(24)
    a=[[int(i==j) for j in R] for i in R]
    s=[[0]*4 for _ in R]
    l=[[0]*4 for _ in R]
    for n in range(24):
        f=common//(div**n*factorial(n))
        for i in R:
            for j in range(i+1):
                s[i][j]+=f*a[i][j]
                l[i][j]+=(f//(n+1))*a[i][j]
        a=[[rate[i]*((a[i-1][j] if i else 0)-a[i][j]) for j in R] for i in R]
    def out(q,e):
        return tuple(tuple(q[i][j]*D//(common*e) for j in range(i+1)) for i in R)
    return out(s,1),out(l,T)
def product(a,v):
    return [sum(p*q for p,q in zip(r,v))//D for r in a]
def minus(v):
    return (v[0],v[1]-v[0],v[2]-v[1],v[3]-v[2])
def flux(rate,u):
    return tuple(x*y//U for x,y in zip(rate,minus(u)))
def norm(u):
    return max(map(abs,u))

def tests(x,steps):
    a=b=c=e=0
    v=[0]*4
    w=[0]*4
    for i,(p,(S,J)) in enumerate(zip(rates,steps)):
        g=[min(x,r)*(D//U) for r in p]
        d=[g0-y for g0,y in zip(g,flux(p,v))]
        f=flux(p,d)
        dw=[u//2-y for u,y in zip(f,flux(p,w))]
        af=norm(flux(p,f))
        w2=norm(flux(p,[r+t//2 for r,t in zip(dw,f)]))+22*af//T
        a+=af
        prev=rates[max(i-1,0)]
        if i:
            b+=norm([u-vv for u,vv in zip(f,left)])
            c+=max((s-r)*max(0,u+2*prevmax//T)//U for s,r,u in zip(prev,p,minus(old)))
        e+=max(s*max(0,-u+2*w2//T)//U for s,u in zip(prev,minus(dw)))
        v=[u+y for u,y in zip(product(S,v),product(J,g))]
        w=product(S,[u+r//(2*T) for u,r in zip(w,f)])
        old=product(S,d)
        left=product(S,f)
        prevmax=norm(f)
    err=a//(T*8)+b//8+c//4+e//T
    return v[-1],w[-1],err

def exp_low(x,m):
    # 1-x/(m*2^84), then 84 squarings.
    assert 0<=x<=23*m
    q=1<<84
    assert Q(2*q,D)+Q(23**2,2*q)<Q(1,10**22)
    y=D-(D*x+q*m-1)//(m*q)
    for _ in range(84):
        y=y*y//D
    return y
def deficit(x,m,y):
    return y*(24*m**3+18*m*m*x+6*m*x*x+x**3)
def verify_reward():
    h=list(map(int,(root/'h.txt').read_text().split()))
    assert len(h)==2071 and min(h)>=0 and max(h)<2*10**9
    G=90
    den=6*G**3*D
    v=den*h[0]
    l=deficit(0,G,D)
    for i in range(1,len(h)):
        assert h[i]>=h[i-1]
        a=exp_low(i,G)
        v+=G*(h[i]-h[i-1])*(l-deficit(i,G,a+10**26))
        l=deficit(i,G,a)
    print("reward lower, billionths",v//den,flush=True)
    assert v//den>=1117875000
def verify_policy():
    steps=list(map(matrices,rates))
    knots=[0]+sorted(set(z))+[22*U]
    B=[]
    C=[]
    Emax=0
    for i,x in enumerate(knots):
        v,w,e=tests(x,steps)
        if i%200==0:print("through knot",i,flush=True)
        if x>0:
            assert e*U+10**28*U<=100*D*min(x,U)
            Emax=max(Emax,e*U//(D*min(x,U)))
        B.append(v)
        C.append(w)
    assert B[0]==C[0]==0
    assert (B[-1]-10**28)*10**6>=4*D*894545 and C[-1]-10**28>D
    print("variation bound below",Emax+1,flush=True)
    m=U
    cov=10**10
    derivative=10**10
    i=1
    for u in sorted(set(knots[1:])|set(range(U//2000,22*U+1,U//2000))):
        x=u
        while x>knots[i]:i+=1
        lo,hi=knots[i-1],knots[i]
        def val(arr):
            return (arr[i-1]*(hi-x)+arr[i]*(x-lo))//(hi-lo)-10**28
        y=exp_low(u,m)
        b=4*D-deficit(u,m,y)//(6*m**3)
        f=(u**5*(y+10**26))//(12*m**5)+1
        cov=min(cov,val(B)*10**9//b)
        derivative=min(derivative,(val(C)*10**9-894540000*f)//b)
    print("coverage and correction lower bounds, billionths",cov,derivative,flush=True)
    assert cov>=894545000 and derivative>=188000000
if __name__=='__main__':
    verify_reward()
    verify_policy()
