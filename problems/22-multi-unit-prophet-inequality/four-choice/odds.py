"""An entire one-parameter class of ordinary laws, verified by rational arithmetic."""
from fractions import Fraction as F
from math import comb
if not __debug__:
    raise SystemExit('assertions must remain enabled')

M = 10**9
w, c = F(2,5), F(3,5)
k = 2
def mass(p):
    return p/(p+M*(1-p))
def body(n,p):
    # E min(2, Bin(n,p)) / p, continued at p=0
    return sum((1-p)**t+(t*p*(1-p)**(t-1) if t else 0) for t in range(n))
def ordinary(n,p):
    q = mass(p)
    a,b = w/p,c/q
    rewards = [(0,1-p),(a,p-q),(a+b,q)]
    v = [F(0)]*(k+1)
    for i in range(n):
        for j in range(k,0,-1):
            v[j] = sum(prob*max(v[j],v[j-1]+x) for x,prob in rewards)
    return v[-1], w*body(n,p)+c*body(n,q)

# Power coefficients on [0,1]. A policy chosen at the midpoint of any
# interval gives one lower polynomial on that whole interval.
def add(x,y):
    return [(x[i] if i<len(x) else 0)+(y[i] if i<len(y) else 0)
            for i in range(max(len(x),len(y)))]
def scale(x,u):
    return [u*v for v in x]
def evaluate(x,t):
    s=F(0)
    for y in x[::-1]: s=s*t+y
    return s

def policy(n,t):
    z=[[F(0)] for _ in range(k+1)]
    for i in range(n):
        for j in range(k,0,-1):
            r=z[j]
            wait=add(r,[c])
            use=add(add(r,[1]),[0]+add(z[j-1],scale(r,-1)))
            z[j]=max([wait,use],key=lambda a:evaluate(a,t))
    return z[-1]
def loss(n,r):
    # minus r times the prophet polynomial
    p=[n*c]
    for i in range(n):
        tail=[(-1)**j*comb(i,j) for j in range(i+1)]
        if i:
            tail=add(tail,[0]+[i*(-1)**j*comb(i-1,j) for j in range(i)])
        p=add(p,scale(tail,w))
    return scale(p,-r)

def bernstein(a,b,x):
    d=len(x)-1
    y=[sum(x[l]*comb(l,i)*a**(l-i)*(b-a)**i for l in range(i,d+1))
       for i in range(d+1)]
    return [sum(y[l]*F(comb(i,l),comb(d,l)) for l in range(i+1))
            for i in range(d+1)]
def cover(n,r):
    p=loss(n,r)
    def check(a,b,depth):
        mid=(a+b)/2
        z=add(policy(n,mid),p)
        coeff=bernstein(a,b,z)
        assert coeff[0]==evaluate(z,a) and coeff[-1]==evaluate(z,b)
        if min(coeff)>=0:
            return 1,depth,min(coeff)
        assert depth<32
        u,f,v=check(a,mid,depth+1)
        x,g,y=check(mid,b,depth+1)
        return u+x,max(f,g),min(v,y)
    return check(F(0),F(1),0)

if __name__=='__main__':
    v,p=ordinary(7,w)
    assert 2000*v<1847*p
    print('seven-draw ratio strictly below 1847/2000')
    r=F(2309,2500)
    a,d,b=cover(8,r)
    print('eight-draw auxiliary polynomial cover',a,'intervals, depth',d,'minimum',b)
    u=F(99,100)
    goal=F(92359,100000)
    assert r-comb(8,2)*mass(u)/k>goal
    assert 1-8*w*(1-u)/(k*u)>goal
    assert goal-F(1847,2000)==F(9,100000)
    print('eight-draw ratio above 92359/100000 over all multipliers')
