"""Compare the two calculations after the classical spin sums have been saved."""
from fractions import Fraction as F
from pathlib import Path
import csv,sys,hashlib
def read(name):
    with open('results/'+name+'.csv') as stream:return list(csv.DictReader(stream))
def main():
    if not __debug__:raise RuntimeError('run with assertions')
    pins=Path('results/layers.sha256')
    if pins.exists():
        for row in pins.read_text().splitlines():
            h,p=row.split(None,1);assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p
    from layer_predict import infer
    D,V=infer()
    assert D==[F(9,4),F(12,5),F(24,7),F(17,3),F(15,8),F(23,6)]
    assert V==[F(1,2),F(1,6),F(9,17),F(11,15),F(5,23)]
    p=read('layer_predictions')
    y=read('layer_measurements')
    assert len(p)==len(y)==36
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('case rows offset spin_abs_error connected_abs_error'.split())
    maximum=[0,0]
    for a,b in zip(p,y,strict=True):
        key=['case','rows','offset']
        assert all(a[k]==b[k] for k in key)
        assert abs(float(b['four'])-float(b['lower'])*float(b['upper'])-float(b['connected']))<1e-15
        e=[abs(float(a[k])-float(b[k])) for k in ('spin','connected')]
        maximum=list(map(max,maximum,e))
        out.writerow([a[k] for k in key]+e)
    print('Exact rational recovery 11/11. Maximum errors for the 36 + 36 predictions',maximum,file=sys.stderr)
    assert max(maximum)<1e-10
if __name__=='__main__':main()
