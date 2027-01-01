"""Certified comparisons of square and mixed-strip observations to the frozen limits."""
import sys,csv,hashlib
from pathlib import Path
from fractions import Fraction as F
from intervals import Box,D,box,ceil,floor
from arch_check import amplitude,interval,read

def limits():
    C=(2+box(2).root()).root()/2
    A=amplitude()
    return A,4*C*A/box(3).root()
def scales():
    s=box(3).root()
    w=(box(6).root()+box(2).root())/4
    return {'regular':box(1),'square':box(2)/s,'mixed':(1+4*w/s+box(2)/s)/4}
def summary(n,case):
    a,b=limits()
    scale=(n*scales()[case]).root(4)
    return a*scale**3,b/scale
def unsigned(x):return max(-x.l,x.h)
def show(x):
    def entry(k,hi):
        a=F(k*10**14,D)
        i=ceil(a) if hi else floor(a)
        return ('-' if i<0 else '')+f'{abs(i)//10**14}.{abs(i)%10**14:014d}'
    return entry(x.l,False),entry(x.h,True)
def main():
    if not __debug__:raise RuntimeError('need assertions')
    pins=Path('results/angle_mass.sha256')
    if pins.exists():
        for r in pins.read_text().splitlines():
            h,p=r.split(None,1);assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
    src=read('results/angle_mass.csv');direct=read('results/angle_direct.csv')
    assert len(src)==24 and len(direct)==18
    intervals={}
    for r in src:
        key=(r['case'],int(r['rows']))
        assert key not in intervals
        p,q=intervals[key]=[interval(r[k+'_lo'],r[k+'_hi']) for k in ('m','B')]
        assert 0<p.l<p.h and 0<q.l<q.h<D
        assert max(p.h-p.l,q.h-q.l)<=10**4
    worst=0.
    for r in direct:
        case=r['case'];case='mixed' if case in ('supplement','reordered') else case
        p,q=intervals[case,int(r['rows'])]
        worst=max(worst,abs(float(r['moment'])/(p.l/D)-1),abs(float(r['crossing'])/(q.l/D)-1))
        assert float(r['flux_residual'])<1e-11
    print('Maximum relative difference in 18 independent strip transfers',worst,file=sys.stderr)
    assert worst<3e-11
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['case','rows']+[k+s for k in ['m_forecast','B_forecast','m_error','B_error','increment_error'] for s in ['_lo','_hi']])
    for case in ['square','mixed']:
        for n in [16,32,64]:
            m,b=intervals[case,n];a,c=summary(n,case)
            diff=(m-intervals[case,n//2][0])/(a-summary(n//2,case)[0])-1
            e=m/a-1;g=b/c-1
            out.writerow([case,n,*sum((list(show(q)) for q in [a,c,e,g,diff]),[])])
            if n==64:
                for name,z,limit in [('return',e,40),('crossing',g,15),('increment',diff,10)]:
                    target=limit*D//1000
                    verdict='pass' if unsigned(z)<target else 'miss' if z.l>=target or z.h<=-target else 'unresolved'
                    print(case,name,show(z),verdict,file=sys.stderr)
if __name__=='__main__':main()
