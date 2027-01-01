"""Rigorous interval calculation of a Laplace transform without sampling rare decorations.
All enclosures use integers with a common denominator. The only outputs converted to
decimal strings use directed division. The main checks use alpha=2/3 and lambda=1.
"""
import math,csv,sys
D=10**145
class Box:
    __slots__=('lo','hi')
    def __init__(self,lo,hi):
        assert lo<=hi
        self.lo=lo;self.hi=hi
    def __add__(x,y):
        y=exact(y)
        return Box(x.lo+y.lo,x.hi+y.hi)
    __radd__=__add__
    def __sub__(x,y):
        y=exact(y)
        return Box(x.lo-y.hi,x.hi-y.lo)
    def __rsub__(x,y):return exact(y)-x
    def __mul__(x,y):
        if isinstance(y,int) and y>=0:return Box(x.lo*y,x.hi*y)
        y=exact(y)
        if min(x.lo,y.lo)>=0:
            return Box((x.lo*y.lo)//D,-((-x.hi*y.hi)//D))
        q=(x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi)
        return Box(min(q)//D,-((-max(q))//D))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=exact(y);assert y.lo>0
        return x*Box(D*D//y.hi,-((-D*D)//y.lo))
    def __rtruediv__(x,y):return exact(y)/x
    def __pow__(x,p):
        assert p>=0
        if p==0:return exact(1)
        u=x**(p//2)
        z=u*u
        return z if p%2==0 else z*x
    def probability(x):return Box(max(0,x.lo),min(D,x.hi))
def exact(k):
    if isinstance(k,Box):return k
    assert isinstance(k,int)
    return Box(k*D,k*D)
def cubert(x):
    l,h=0,2*D
    while h-l>1:
        q=(l+h)//2
        if q**3<=x.lo*D*D:l=q
        else:h=q
    while h**3<x.hi*D*D:h+=1
    assert l**3<=x.lo*D*D and h**3>=x.hi*D*D
    return Box(l,h)
def expminus(x):
    assert 0<=x.lo<=x.hi<=D
    s=a=exact(1)
    for k in range(1,75):
        a=a*x/k
        s=s-a if k%2 else s+a
    return Box(s.lo-a.hi,s.hi).probability()
y=math.isqrt(5*D*D)
rho=(Box(y,y+1)-1)/2
p=1-rho
mu=2+p
tau=cubert(mu)
def func(z):
    return (z*z*(rho+p*z)).probability()
def bins(N):
    ends=[1+(tau-1)*i/N for i in range(N+1)]
    cells=[]
    for l,u in zip(ends,ends[1:]):
        mass=1/(l*l)-1/(u*u)
        mean=2*(u-l)/mass
        lo,hi=l**3,u**3
        b=(mean-lo)/(hi-lo)
        assert 0<b.lo<b.hi<D
        cells.append((lo,mean,hi,mass,b))
    return cells
def bounds(m,N):
    assert m%2==0
    z=expminus(1/(mu**(3*m//2)))
    z2=func(z)
    powers=1/(tau*tau)
    total=exact(0)
    cutoff=m*3//2+58
    # Within a unit depth interval the final-step input is affine in v=mu^fraction.
    # Each iterate of func is convex on [0,1]. Use Jensen and the endpoint chord.
    def base(v):return (z+(z2-z)*((v-1)/(mu-1))).probability()
    cells=bins(N)
    a=[base(c[0]) for c in cells]+[base(cells[-1][2])]
    c=[base(row[1]) for row in cells]
    weight=exact(1)
    for j in range(cutoff):
        term=exact(0)
        for i,(_,_,_,mass,b) in enumerate(cells):
            chord=(1-b)*a[i]+b*a[i+1]
            term=term+mass*Box(c[i].lo,chord.hi)
        total=total+weight*term
        weight=weight*powers
        a=[func(v) for v in a];c=[func(v) for v in c]
    total=(total+Box(0,weight.hi)).probability()
    for _ in range(m):total=func(total)
    # Quantitative theorem for all m, alpha=2/3, lambda=1.
    error=2/(mu**(m//2))+12/(mu**m)
    return total,error

def show(x,up=False,digits=14):
    f=10**digits
    y=(x*f+(D-1 if up else 0))//D
    return str(y//f)+'.'+str(y%f).zfill(digits)
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('m bins lower upper limit_error limit_lower limit_upper'.split())
    for m in (0,4,8,12,16,24,32,48,64):
        N=128 if m<32 else (512 if m<64 else 1536)
        z,e=bounds(m,N)
        out.writerow([m,N,show(z.lo),show(z.hi,True),show(e.hi,True),show(max(0,z.lo-e.hi)),show(min(D,z.hi+e.hi),True)])
        sys.stdout.flush()
if __name__=='__main__':main()
