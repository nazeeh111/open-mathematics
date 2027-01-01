"""Rational interval scoring for three equal-height difference comparisons.
The logarithmic-slope tests use exact powers, with logs for display only.
"""
from fractions import Fraction as F
from math import log2
from pathlib import Path
import hashlib,csv,sys
from arch_check import read
from neighbors import fmt

def I(row,name):
    v=(F(row[name+'_lo']),F(row[name+'_hi']))
    assert 0<v[0]<=v[1]
    return v
def minus(a,b):return a[0]-b[1],a[1]-b[0]
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,q):return tuple(sorted(t*q for t in a))
def ratio(a,b):
    assert b[0]*b[1]>0
    t=[x/y for x in a for y in b]
    return min(t),max(t)
def absolute(x):
    return (0 if x[0]<=0<=x[1] else min(map(abs,x))),max(map(abs,x))
def compare(t,cut):
    a,b=absolute(t)
    return 'pass' if b<cut else ('miss' if a>=cut else 'unresolved')
def show(t,places=28):return [fmt(x,i,places) for i,x in enumerate(t)]
def modes(j):
    t=[F(68-j,64),F(68+j,64)]
    return (sum(5*x-15*x**3+9*x**5 for x in t)/2,
            sum(7*x-42*x**3+63*x**5-27*x**7 for x in t)/2)
def coefficients():
    w={a:[x-y for x,y in zip(modes(a),modes(0))] for a in (2,3,4)}
    det=w[4][0]*w[2][1]-w[4][1]*w[2][0]
    r=w[2][0]/w[4][0]
    t=(w[3][0]*w[2][1]-w[3][1]*w[2][0])/det
    u=(w[4][0]*w[3][1]-w[4][1]*w[3][0])/det
    assert (r,t,u)==(F(1289,5168),F(89767925,383202304),F(1849757,1408832))
    return r,t,u
def load():
    for x in Path('results/harmonics.sha256').read_text().splitlines():
        h,n=x.split(None,1);assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h
    cases=[(n,j) for n in [2,4,6,16,32,64] for j in (0,2,3,4)]
    def indexed(table,count):
        rows=read('results/'+table+'.csv')
        assert len(rows)==count
        d={(int(r['rows']),int(r['j'])):r for r in rows}
        assert len(d)==len(rows)
        return d
    raw=indexed('harmonics',24)
    assert list(raw)==cases
    for n,j in raw:
        for k in ['m','B']:
            a,b=I(raw[n,j],k);assert b-a==F(1,10**60)
    direct=indexed('harmonics_direct',12)
    assert list(direct)==cases[:12]
    peak=0.
    for (n,j),row in direct.items():
        assert float(row['flux_residual'])<1.e-11
        for k,m in [('moment','m'),('crossing','B')]:
            peak=max(peak,abs(float(row[k])/float(raw[n,j][m+'_lo'])-1))
    assert peak<1e-11
    print('Direct small-strip maximum relative difference',peak,file=sys.stderr)
    if '--before-dual' not in sys.argv:
        dual=indexed('harmonic_dual',20)
        assert list(dual)==[r for r in cases if r[0]!=6]
        for k,row in dual.items():
            a,b=I(row,'B');x,y=I(raw[k],'B')
            assert a<=x<=y<=b and b-a==F(1,10**40),k
        print('20 independent transmission intervals enclose the first calculation',file=sys.stderr)
    return raw

def main():
    if not __debug__:raise RuntimeError('use assertions')
    raw=load();r,t,u=coefficients()
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['observable','rows','trial','forecast_lo','forecast_hi','measured_lo','measured_hi',
                'relative_error_lo','relative_error_hi','target'])
    for k in ['B','m']:
        rel={}
        for n in (2,4,6,16,32,64):
            a,b,c,d=[I(raw[n,j],k) for j in (0,2,3,4)]
            y,z,x=minus(b,a),minus(c,a),minus(d,a)
            rel[n]=ratio(x,a)
            def report(name,forecast,value,scale,limit):
                residual=ratio(minus(forecast,value),scale)
                verdict=compare(residual,limit) if k=='B' and n==64 else 'descriptive'
                w.writerow([k,n,name,*show(forecast,40),*show(value,40),*show(residual),verdict])
            report('equal_height',a,d,a,F(4,n**4))
            report('fifth',mul(x,r),y,y,F(1,100))
            report('fifth_seventh',plus(mul(x,t),mul(y,u)),z,z,F(1,1000))
        q=ratio(rel[32],rel[64])
        assert q[0]>0
        verdict='descriptive'
        if k=='B':
            verdict=('pass' if q[0]**2>2**7 and q[1]**2<2**9 else
                     'miss' if q[1]**2<=2**7 or q[0]**2>=2**9 else 'unresolved')
        print(k,'32 to 64 slope for the largest variation',log2(float(q[0])),verdict,file=sys.stderr)
        w.writerow([k,64,'ratio_32_over_64','','',*show(q,30),'','',verdict])
if __name__=='__main__':main()
