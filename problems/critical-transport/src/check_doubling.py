"""Check the public log errors without recomputing any compressed tensors."""
from pathlib import Path
import csv,sys,math,json,subprocess,itertools
def main():
    if not __debug__:raise ValueError('assertions required')
    for script,name in [('doubling_score','doubling_scores'),('doubling_precision','doubling_precision')]:
        data=subprocess.check_output([sys.executable,'-B','src/'+script+'.py'],text=True)
        A=list(csv.DictReader(data.splitlines()))
        B=list(csv.DictReader(open('results/'+name+'.csv')))
        assert len(B)==(6 if script=='doubling_score' else 3)
        for r,s in zip(A,B,strict=True):
            for k,x in r.items():assert x==s[k] or math.isclose(float(x),float(s[k]),rel_tol=1e-9,abs_tol=1e-12),(k,x,s[k])
    rows=list(csv.DictReader(open('results/doubling_scores.csv')))
    high=[x for x in rows if x['cap']=='192']
    assert len(high)==3 and all(x['negative']=='0' for x in rows)
    assert max(abs(float(x['shifted_two'])) for x in high)<.004
    avg=lambda f:sum(abs(float(t[f])) for t in high)/3
    assert avg('shifted_two')<min(avg(x) for x in ('leading','walk','shifted_walk'))
    assert avg('two_rms')<avg('walk_rms')
    print('Reference-loop mean absolute log2 error',round(avg('shifted_two'),9),'across all three prospective targets')
    print('Largest absolute fractional discrepancy against higher-cap measurements',
          format(max(abs(2**float(t['fixed_error'])-1) for t in B),'.5%'))
if __name__=='__main__':main()
