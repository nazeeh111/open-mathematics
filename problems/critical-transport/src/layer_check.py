"""Compare frozen decimal predictions to integer-transfer bounds as rational numbers."""
from fractions import Fraction as F
import csv,sys,hashlib
from pathlib import Path

def records(f):
    with open(f) as f0:return list(csv.DictReader(f0))
def main():
    if not __debug__:raise RuntimeError('run without -O')
    pins=Path('results/layers.sha256')
    if pins.exists():
        for row in pins.read_text().splitlines():
            h,p=row.split(None,1);assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p
    bounds=records(sys.argv[1] if len(sys.argv)>1 else 'results/layer_bounds.csv')
    preds=records('results/layer_predictions.csv')
    measurements=records('results/layer_measurements.csv')
    assert len(preds)==len(bounds)==len(measurements)==36
    m={};cases=set()
    for p,b,r in zip(preds,bounds,measurements,strict=True):
        tags=('case','rows','offset')
        assert all(p[k]==b[k]==r[k] for k in tags)
        name=p['case'];d=int(p['offset'])
        assert (name,d) not in cases;cases.add((name,d))
        for key in ('spin','connected'):
            v=F(p[key]);w=F(r[key])
            lo,hi=F(b[key+'_lo']),F(b[key+'_hi'])
            assert 0<lo<=hi<1 and hi-lo<=F(2,10**21)
            assert max(abs(lo-w),abs(hi-w))<F(1,10**12)
            m[name,key]=max(m.get((name,key),0),abs(v-lo),abs(v-hi))
    for k,v in sorted(m.items()):print(*k,v,f'{float(v):.8g}')
    assert max(m.values())<F(1,10**10)
    print('72/72. Worst guaranteed error at most',max(m.values()))
if __name__=='__main__':main()
