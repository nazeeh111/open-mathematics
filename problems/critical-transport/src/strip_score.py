"""Compare every prediction against lower and upper bounds on the measured moments."""
import csv,sys
from pathlib import Path
from fractions import Fraction as F
from strip_bounds import NAMES

def main():
    if not __debug__:raise RuntimeError('run with assertions')
    def read(f):
        with open(f) as s:return list(csv.DictReader(s))
    preds=read('results/strip_forecasts.csv')
    bounds=read(sys.argv[1] if len(sys.argv)>1 else 'results/strip_bounds.csv')
    assert [int(r['rows']) for r in bounds]==list(range(1,len(bounds)+1))
    assert len(preds)==48
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['rows','rule']+[k+s for k in NAMES for s in ['_lo','_hi']]+['score2_max','score4_max'])
    def signed(x,up):
        n=10**10
        r=-((-n*x)//1) if up else (n*x)//1
        return ('-' if r<0 else '')+f'{abs(r)//n}.{abs(r)%n:010d}'
    for r in preds:
        h=int(r['rows'])
        if h>len(bounds):continue
        t=bounds[h-1]
        v=[(F(r[k])/F(t[k+'_hi'])-1,F(r[k])/F(t[k+'_lo'])-1) for k in NAMES]
        assert all(a<=b for a,b in v)
        scores=[max(abs(j) for i in inds for j in v[i]) for inds in ((1,4),(1,2,4,5))]
        out.writerow([h,r['rule']]+[signed(y,z) for w in v for z,y in enumerate(w)]+[signed(q,1) for q in scores])
        if h in (12,16):
            print(h,r['rule'],'error bounds in percent',*(round(100*float(x),6) for x in scores),file=sys.stderr)
if __name__=='__main__':main()
