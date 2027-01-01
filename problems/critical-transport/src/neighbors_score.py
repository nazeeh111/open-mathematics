"""Verify the two-source identities numerically and score the original constants.
Score corrections separately. The finite proof is in the manuscript.
"""
from pathlib import Path
from fractions import Fraction as F
from intervals import box,D
from arch_check import interval,read
from angle_score import show
import hashlib,sys,csv

def main():
    if not __debug__:raise RuntimeError('assertions required')
    for row in Path('results/neighbors.sha256').read_text().splitlines():
        h,p=row.split(None,1)
        assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
    src=read('results/neighbors.csv')
    direct=read('results/neighbors_direct.csv')
    assert [int(r['rows']) for r in src]==[*range(1,9),16,32,64]
    assert [int(r['height']) for r in direct]==list(range(1,9))
    def get(z,k):return interval(z[k+'_lo'],z[k+'_hi'])
    mass={int(z['rows']):get(z,'B') for z in read('results/strip_bounds.csv')}
    mass[0]=box(1)
    d=box(2).root()/2;c=(2-box(2).root()).root()/2
    r=1-d;x=r.root()
    primary=2*d/(3*box(3).root()*c)
    revised=primary/(2*c)
    worst=0.
    def meet(u,v):return max(u.l,v.l)<=min(u.h,v.h)
    for i,z in enumerate(src):
        n=int(z['rows'])
        assert F(z['defect_lo'])<=0<=F(z['defect_hi'])
        for u in ('B','A','L','prob','two_over_one','defect','scaled_two','scaled_gap'):
            assert 0<F(z[u+'_hi'])-F(z[u+'_lo'])<=F(2,10**22)
        B,A,L,p,l=[get(z,t) for t in ('B','A','L','prob','two_over_one')]
        assert meet(p,r*(1-l)) and meet(A,c*(B-L)) and meet(p,2*c*A/B) and meet(L/B,l)
        assert meet(get(z,'scaled_two'),n*l) and meet(get(z,'scaled_gap'),n*(r-p))
        if n in mass:assert meet(B,mass[n])
        if n-1 in mass:assert (x/c*(mass[n-1]-B)).h<L.l
        if n+1 in mass:assert ((B-mass[n+1])/(2*c*x**3)).l>L.h
        if i<len(direct):
            e=direct[i]
            assert int(e['side_columns'])==40*(n+1)
            for t in ('A','L'):
                worst=max(worst,abs(float(e[t])/float(z[t+'_lo'])-1))
                assert float(e[t+'_change'])<1.e-11
    assert worst<1e-11
    print('Largest relative difference in 16 direct two-path sums',worst,file=sys.stderr)
    print('All 11 defect enclosures contain zero. Finite cutting bounds hold where available.',file=sys.stderr)
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['origin','observable','height','forecast_lo','forecast_hi','measured_lo','measured_hi',
                'error_lo','error_hi','verdict'])
    for label,k in [('prospective',primary),('after_measurement',revised)]:
        for name,a in [('scaled_two',k),('scaled_gap',r*k)]:
            m=get(src[-1],name)
            error=m/a-1
            verdict='pass' if max(-error.l,error.h)<D//20 else 'miss' if error.l>=D//20 or error.h<=-D//20 else 'unresolved'
            w.writerow([label,name,64,*show(a),*show(m),*show(error),verdict if label=='prospective' else 'retrospective'])
if __name__=='__main__':main()
