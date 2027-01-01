"""Measurements of two return statistics followed by a dispersion-free root forecast."""
import csv,sys,math,itertools,collections,numpy as np
from scipy.optimize import brentq
SIZES={3:(8,12,16,24,32,48,64,96,128),4:(8,12,16,20,24,32,40),5:(6,8,10,12,16,20,24)}
TESTS=((0,0),(0,1),(-.03,1),(.03,1))
def scale(d,L):return (L**2, L**2*math.sqrt(math.log(L)),L**2.5)[d-3]
def walk_stats(d,L):
    """Each absolute mode appears with its signed permutation orbit."""
    terms=[]
    for modes in itertools.combinations_with_replacement(range(1+L//2),d):
        if not modes[-1]:continue
        count=math.factorial(d)//math.prod(math.factorial(v) for v in collections.Counter(modes).values())
        count*=2**sum(0<x<L/2 for x in modes)
        h=[4*math.sin(math.pi*x/L)**2 for x in modes]
        A=math.fsum(h)
        B=math.fsum(y*(1-y/8) for y in h)
        C=A-math.fsum(a*b for a,b in itertools.combinations(h,2))/(4*(d-1))
        terms.append((count,A,B,C))
    wt,*lams=np.array(terms).T
    assert sum(wt)==L**d-1
    s=scale(d,L)
    return [(m,math.fsum(wt/lam)/L**d,math.fsum(wt/lam**2)/s**2) for m,lam in zip("ABC",lams)]
def predictions(d,L,H):
    # Only dimension, side length and the second walk statistic are needed for scaled predictions.
    tau=scale(d,L)/(L*L)
    M=min((L-1)//2,math.floor(L**(2/3)+1.e-10))
    modes=collections.Counter()
    for p in itertools.combinations_with_replacement(range(1+M),d):
        if not p[-1]:continue
        wt=math.factorial(d)//math.prod(math.factorial(v) for v in collections.Counter(p).values())
        modes[sum(i*i for i in p)]+=wt*2**sum(x>0 for x in p)
    B=4*math.pi**2*tau*np.asarray(list(modes))
    w=np.asarray(list(modes.values()))
    R=w/B**2
    assert R.sum()<H
    for a,b in TESTS:
        def leading(z):return 1/z+(b/z)**2-z*H-a
        def improved(z):return leading(z)+z*z*np.sum(R/(B+z))
        roots=[brentq(f,1.e-7,1.e4,xtol=1.e-13) for f in (leading,improved)]
        assert 0<roots[0]<roots[1]
        yield a,b,M,*roots,b/roots[1]
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('d L rule W H a b cutoff leading forecast mean_forecast'.split())
    for d,ls in SIZES.items():
        for L in ls:
            for m,W,H in walk_stats(d,L):
                for row in predictions(d,L,H):out.writerow([d,L,m,W,H,*row])
            sys.stdout.flush()
if __name__=='__main__':main()
