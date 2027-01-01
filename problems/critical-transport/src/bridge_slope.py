"""The law of a continuum irreducible bridge slope.
Integrate two independent representations of its generalized Stieltjes transform.
The reported quadrature changes are numerical diagnostics, not proof bounds.
"""
import math,csv,sys
import numpy as np
from scipy.special import roots_legendre,gamma,polygamma
p=.75;h=.625;beta=math.pi*h
const=math.sqrt(math.pi)*gamma(h+.5)/(2*gamma(h))
base=gamma(1-p)*gamma(1+p)
tail=2**(2*h)*const*gamma(1-p)/gamma(1+p)*beta**(2*p-1)
var=2*polygamma(1,h)/math.pi**2
def quadrature(order,limit):
    z,w=roots_legendre(order)
    return (z+1)*limit/2,w*limit/2
def f(x):
    return const*np.cosh(x*(math.pi/2))**(-2*h)
def domega(x):
    y=f(x)
    return y,-beta*y*np.tanh(math.pi/2*x)
def Mderiv(x,d,w):
    a,da=domega(x[:,None]-d)
    b,db=domega(x[:,None]+d)
    A=a@w;B=b@w;Ap=da@w;Bp=db@w
    c=math.cos(p*math.pi)
    den=A*A+2*c*A*B+B*B
    return (Bp*den-B*(2*A*Ap+2*c*(A*Bp+Ap*B)+2*B*Bp))/(den*den)
def survival(x,order):
    # t=u^4 removes both endpoint singularities. Integrate out to t=50 or 105.
    u,a=quadrature(order,50**.25)
    v,b=quadrature(order,105**.25)
    Q=x[:,None]+u[None,:]**4
    r=Q.ravel()
    z=np.concatenate([Mderiv(r[i:i+256],v**4,4*b) for i in range(0,len(r),256)])
    return -(z.reshape(Q.shape)@(4*a))/base
def check():
    import scipy.integrate as si
    q=np.array([0.,.1,.25,.5,.75,1.,1.5,2.,3.,4.,5.,6.,8.,10.,12.,16.,20.])
    x,w=quadrature(160,27.)
    count=len(q)
    all_x=np.concatenate([q,x])
    a,b=[survival(all_x,m) for m in [144,256]]
    delta=abs(a-b)
    assert abs(b[0]-.5)<1e-7 and min(b)>0
    assert max(np.diff(b[:count]))<0
    v=b[count:]
    unitvar=float(w@(x*v)*4)
    print('variance',var,7*var,unitvar,'difference',unitvar-7*var,file=sys.stderr)
    assert abs(unitvar-7*var)<1e-6
    for z in [1j,.3+.9j,1+2j,-.5+1.5j,4j,5+1j]:
        inv=si.quad_vec(lambda y:(z-y)**(-p)*f(y),-35,35,epsabs=1e-13,epsrel=1e-13)[0]
        est=z**p+w@(p*((z+x)**(p-1)-(z-x)**(p-1))*v)
        print('transform identity',z,abs(est*inv-1),file=sys.stderr)
        assert abs(est*inv-1)<2e-7
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('x ordinary_tail irreducible_tail change_on_refinement asymptotic_ratio'.split())
    for i,t in enumerate(q):
        u=si.quad(f,t,60,epsabs=1.e-26,epsrel=1e-12)[0]
        out.writerow([t,u,b[i],delta[i],b[i]/(tail*t**(2*p)*math.exp(-beta*t)) if t else ''])
if __name__=='__main__':check()
