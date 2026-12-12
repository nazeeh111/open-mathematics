"""Upper Gaussian certificate. Only standard Python modules are used.

All comparisons are integer comparisons. Decimal multiplies encoded
nonnegative integer polynomials with the Inexact signal trapped.
"""
import json
import math
import decimal
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")

M=2048                       # inverse mesh
L=4*M                        # grid boundary
D=10**21                     # mass units
Q=10**56                     # Taylor units
N=192
assert 41**(N+1)*10**36 < math.factorial(N+1)
assert 2*3**41*10**32 < Q

def arc(x):
    s=sum(F((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(50))
    return s,s+F(1,101*x**101)

a,b=arc(5)
c,d=arc(239)
pi=(16*a-4*d)*Q
P=pi.numerator//pi.denominator
assert 3*Q<P and (16*b-4*c)*Q<P+2
step=[Q//(2*j+1) for j in range(N+1)]

def area(x,y):
    """Return D times the Gaussian mass from 0 to sqrt(2x/y), error < 2."""
    assert 0<=x<=41*y
    r=step[-1]
    for j in range(N,0,-1):
        r=step[j-1]-(x*r)//(j*y)
    s=math.isqrt(x*Q**3//(y*P))
    return r*s*D//(Q*Q)

def kernel(T,i):
    # Symmetric truncated lower masses for the nearest integer to M*noise.
    u=3*T**3
    v=8*M**2*(3*i*i+3*i+1)
    out=[]
    j=0
    while u*(2*j+1)**2<=41*v:
        value=area(u*(2*j+1)**2,v)
        p=2*value if j==0 else value-last
        out.append(max(0,p-4))
        last=value
        j+=1
    assert len(out)>0
    out=out[:0:-1]+out
    assert sum(out)<=D
    return out

# Each product coefficient is <=D**2, so the encoding has no carries.
width=44
def multiply(p,q):
    assert sum(p)<=D and sum(q)<=D
    def encode(a):
        return decimal.Decimal("".join(str(v).zfill(width) for v in a))
    prec=width*(len(p)+len(q))
    assert prec < decimal.MAX_EMAX
    with decimal.localcontext() as ctx:
        ctx.prec=prec
        ctx.Emax=prec+1
        ctx.traps[decimal.Inexact]=True
        t=encode(p)*encode(q)
        raw=format(t,"f").zfill(prec-width)
    assert len(raw)==prec-width
    k=len(q)//2
    return [int(raw[j*width:(j+1)*width])//D for j in range(k,k+len(p))]

def check():
    table=json.loads(Path(__file__).with_name("upper.json").read_text())
    assert (table["T"],table["step"],table["units"])==(96,64,10000)
    T=96
    assert len(table["actions"])==T
    # U=A/units after linear interpolation.
    stride=M//64
    units=stride*10000
    denom=units*2*T
    pops=[0]*(units*4+1)     # nonnegative magnitudes
    w=[0]*(2*L+1)
    w[L]=D
    for i,row in enumerate(table["actions"]):
        assert len(row)==257 and row[0]==0
        assert all(type(x) is int and 0<=x<=40000 for x in row)
        assert w==w[::-1] and sum(w)<=D
        p=[0]*(2*L+1)
        for j,wt in enumerate(w):
            if wt==0:continue
            b,r=divmod(abs(j-L),stride)
            z=row[b]*(stride-r)+(row[b+1]*r if r else 0)
            pops[z]+=wt
            dest=j*denom+(z*M if j<L else -z*M)
            m,v=divmod(dest,denom)
            assert 0<=m<=2*L and (m<2*L or v==0)
            p[m]+=wt*(denom-v)//denom
            if v:p[m+1]+=wt*v//denom
        w=multiply(p,kernel(T,i))
    assert w==w[::-1] and sum(w)<=D
    loss=D-sum(w)
    cost=sum(abs(j-L)*v for j,v in enumerate(w))
    assert 10**10*loss<D
    assert 10000*cost<1483*2*M*D
    print("Tracked half absolute moment, upper units 1e-9:",cost*10**9//(2*M*D)+1)
    print("Lost mass, upper units 1e-15:",loss*10**15//D+1)

    # Grid call comparisons at l/100, 0<=l<=400.
    # Twice the call for the symmetric step control from retained mass
    # is E[(|U|-z)_+]. Add 4 times all missing mass.
    assert 0<=T*D-sum(pops)<=T*loss
    tot=moment=0
    worst=-D
    for z in range(4*units,-1,-1):
        tot+=pops[z]
        moment+=z*pops[z]
        if z % (units//100):continue
        # Lower bound for phi(x), x=z/units, by odd Taylor.
        a=F(z*z,2*units*units)
        val=F(1)
        for k in range(79,0,-1):
            val=1-val*a/k
        density=val*math.isqrt(Q**3//(2*(P+2)))/Q
        tail=F(D//2-area(z*z,2*units*units)+2,D)
        normal=density-F(z,units)*tail
        call=F(moment-z*tot,2*units*T*D)+F(2*loss,D)
        worst=max(worst,call-normal)
    assert worst<F(1,10000)
    print("Largest excess on the call grid, upper units 1e-9:",worst*10**9//1+1)
    # Each step has drift rounding MSE <=1/(4M^2).
    # Gaussian rounding has MSE <=1/(4M^2) without any tail clipping.
    assert 10000**2*T<8*M**2*17**2
    assert F(1483,10000)+F(17,10000)+F(2,100000)+F(11,200000)<F(1501,10000)
    print("Upper Gaussian comparison verified.")

if __name__=="__main__":
    check()
