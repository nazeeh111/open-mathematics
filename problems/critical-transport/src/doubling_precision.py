"""Diagnostic only. Compare high cap against the original fixed reference and the refined one."""
from doubling_score import read
import csv,math,sys
def main():
    A=read('doubling_hi')
    previous={float(t['n']):t for t in csv.DictReader(open('results/doubling_scores.csv')) if t['cap']=='192'}
    F={float(t['n']):t for t in csv.DictReader(open('results/doubling_forecasts.csv')) if t['cap']=='192' and t['j']=='1'}
    assert set(A)=={(k,n,256) for k in (20,40) for n in [*F,2.]}
    def values(k,n):
        v=[complex(*z) for z in A[k,n,256]['values']]
        assert min(z.real for z in v)>0 and len(v)==2*k-2
        return v
    center=lambda x:(x[len(x)//2-1]+x[len(x)//2]).real/2
    ratio=lambda n:center(values(40,n))/center(values(20,n))
    ref=ratio(2.)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('n measured fixed_error updated_error cap_delta predicted_profile_rms fixed_profile_rms max_imag'.split())
    profile=list(csv.DictReader(open('results/doubling_forecasts.csv')))
    for n,r in sorted(F.items()):
        rr=ratio(n);beta=float(r['beta'])
        pred=ref*2**(1-beta)
        fixed=float(r['shifted_two'])
        v=[z.real**beta for z in values(40,2.)]
        p=[float(t['two_profile']) for t in profile if t['cap']=='192' and float(t['n'])==n]
        X=values(40,n)
        rms=lambda z:math.sqrt(math.fsum(((x.real/center(X))*center(z)/w-1)**2 for j,(x,w) in enumerate(zip(X,z,strict=True),1) if .25<=j/79<=.75)/40)
        out.writerow([n,rr,math.log2(rr/fixed),math.log2(rr/pred),math.log2(rr/float(previous[n]['ratio'])),
                      rms(v),rms(p),max(abs(x.imag) for x in X+values(20,n))])
if __name__=='__main__':main()
