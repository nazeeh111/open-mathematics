"""Real frames from two circles of a rectangular complex torus.

Numerical rows use a centered Gaussian Fourier series. The proof and the
rational asymptotic certificate in rate.py do not depend on these approximations.
"""
import argparse
import itertools
import math
import numpy as np

ASPECT=0.8314147636073805


def validate(m,t):
    if type(m) is not int or m<2 or not math.isfinite(t) or not (0.05<=t<=10):
        raise ValueError('use integer m >= 2 and 0.05 <= t <= 10')


def frame(m,t=ASPECT,*,delete=True,unit=False,sobolev=True):
    """Floating approximation. A printed matrix needs its own certificate."""
    validate(m,t)
    if math.pi*m*t/4>685:
        raise ArithmeticError('a Fourier mode risks underflow, use higher precision')
    theta=.5/m
    shift=.5+theta/m
    x=np.arange(m)/m
    cols=[]
    for label in range(m%2,m+1,2):
        # Residue alpha = label/(2m). Its conjugate is handled below.
        h=label/(2*m)
        values=[]
        energy=0.
        # The dominant real exponent is identical for the two evaluations
        # after scaling by a common factor, also at large m.
        d=min(h,0.5-h)
        for alpha in (h,h+.5):
            alpha-=round(alpha)
            j=np.arange(-16,17)+alpha
            terms=np.exp(-math.pi*m*t*(j*j-d*d)-2j*math.pi*m*shift*j)
            z=terms.sum()
            if abs(z)<1.e-295 or not np.isfinite(z):
                raise ArithmeticError('lost a Fourier mode on one circle, use higher precision')
            energy+=math.sqrt(m)*np.dot(abs(terms)**2,1+4*math.pi**2*m*j*j)
            values.append(z*np.exp(2j*math.pi*m*alpha*x))
        v=np.concatenate(values)
        v/=math.sqrt(energy) if sobolev else np.linalg.norm(v)
        if label==0 or label==m:
            cols.append(v.real)
        else:
            cols.extend((np.sqrt(2.)*v.real,np.sqrt(2.)*v.imag))
    a=np.column_stack(cols)
    if any(np.any(np.max(abs(w),axis=0)<1.e-295) for w in (a[:m],a[m:])):
        raise ArithmeticError('lost a real column on one circle, use higher precision')
    u=a/np.linalg.norm(a,axis=0)
    if not np.allclose(u.T@u,np.eye(m),atol=2.e-11,rtol=0):
        raise ArithmeticError('Fourier normalization lost precision')
    if delete:
        a=a[:-1]
    d=np.linalg.norm(a,axis=1)[:,None]
    return a/(d if unit else d.max())


def kernel(x,t,other):
    # log of the metric theta factor, by the convergent product
    out=math.pi*t/4 if other else math.log(abs(2*math.sin(math.pi*x)))
    c=math.cos(2*math.pi*x)
    for j in range(1,2+math.ceil(24/(math.pi*t))):
        a=math.exp(-math.pi*t*(2*j-int(other)))
        out+=math.log1p(a*a-2*a*c)
    return out


def point_values(m,t):
    validate(m,t)
    nodes=[(i/m,h) for h in (0,1) for i in range(m)]
    p=np.zeros((2*m,2*m))
    for i,(x,h) in enumerate(nodes):
        for j,(y,k) in enumerate(nodes):
            if i!=j:
                p[i,j]=kernel(x-y,t,h!=k)
    return p


def exact_log_dets(m,t,tests):
    """Log absolute determinants of high precision rounded integer rows."""
    from finite import F, raw, rounded
    x=rounded(raw(m,F(str(t))),places=45)
    def logdet(b):
        a=[x[i].copy() for i in b]
        prev=1
        for i in range(m-1):
            j=max(range(i,m),key=lambda k:abs(a[k][i]))
            a[i],a[j]=a[j],a[i]
            v=a[i][i]
            if v==0:
                raise ArithmeticError('inconclusive at 45 decimal places')
            for j in range(i+1,m):
                for k in range(i+1,m):
                    a[j][k],r=divmod(a[j][k]*v-a[j][i]*a[i][k],prev)
                    if r:
                        raise ArithmeticError('integer elimination')
            prev=v
        d=abs(a[-1][-1])
        if d==0:
            raise ArithmeticError('inconclusive at 45 decimal places')
        return math.log(d)-m*45*math.log(10)
    return np.array([logdet(b) for b in tests])


def test_formula(m,t):
    """Check all exchanges by comparing to determinants at small m."""
    validate(m,t)
    if m>10:
        raise ValueError('exhaustive determinant test limited to m=2,...,10')
    a=frame(m,t,delete=False)
    tests=np.array(list(itertools.combinations(range(2*m),m)))
    sign,logdet=np.linalg.slogdet(a[tests])
    p=point_values(m,t)
    model=[]
    for b in tests:
        x=((int(sum(b))%m)-.5)/m
        h=int(sum(b>=m))%2
        model.append(kernel(x,t,h)+.5*p[b[:,None],b].sum())
    gap=logdet-np.array(model)
    if np.any(sign==0) or not np.isfinite(gap).all() or np.ptp(gap)>1.e-8:
        import sys
        print('Double precision inconclusive. Retrying with 45-place integer rows.',file=sys.stderr)
        gap=exact_log_dets(m,t,tests)-np.array(model)
    if not np.isfinite(gap).all() or np.ptp(gap)>1.e-8:
        raise ArithmeticError('determinant diagnostic inconclusive even at higher precision')
    return len(tests),float(np.ptp(gap))


def bounds(m,t):
    """Bounds on log kappa without enumerating bases, evaluated numerically.

    For each possible exchange, take the largest m-1 point interactions.
    Evaluate the determinant ratio at that subset, and bound a possible
    improvement by the full range of the discrete final theta factor.
    Translations by 1/m preserve the last factor. Translating by it/2
    exchanges the circles and preserves the last factor only for even m.
    For either parity the upper bound uses all values of that factor and
    the lower witness only needs departing index zero. Complete grid.
    """
    p=point_values(m,t)
    theta=np.array([[kernel((i-.5)/m,t,h) for i in range(m)] for h in (0,1)])
    lo,hi=0.,0.
    for j in range(1,2*m):
        f=p[j]-p[0]
        f[[0,j]]=-np.inf
        s=np.argsort(f)[-(m-1):]
        v=float(f[s].sum())
        i=int(sum(s))%m
        k=int(sum(s>=m))%2
        delta=theta[(k+int(j>=m))%2,(i+j)%m]-theta[k,i]
        lo=max(lo,v+delta)
        hi=max(hi,v+float(theta.max()-theta.min()))
    return lo,hi


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int)
    p.add_argument('--t',type=float,default=ASPECT)
    p.add_argument('--mode',choices=['matrix','test','bounds'],default='matrix')
    p.add_argument('--unit',action='store_true')
    p.add_argument('--parseval',action='store_true',help='whiten on the complete grid before deletion and scaling')
    a=p.parse_args()
    try:
        validate(a.m,a.t)
    except ValueError as error:
        p.error(str(error))
    if a.mode=='matrix':
        import sys
        np.savetxt(sys.stdout,frame(a.m,a.t,unit=a.unit,sobolev=not a.parseval),delimiter=',',fmt='%.17g')
    elif a.mode=='test':
        if not 2<=a.m<=10:
            p.error('exhaustive determinant test limited to m=2,...,10')
        n,err=test_formula(a.m,a.t)
        print(n,'bases, range of log residuals',err)
    else:
        lo,hi=bounds(a.m,a.t)
        print('floating range of normalized log imbalance on 2m rows',lo/a.m,hi/a.m)
