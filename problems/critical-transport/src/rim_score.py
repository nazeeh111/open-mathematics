"""Compare local boundary measurements against the separately committed profile law."""
import json,math,csv,sys,itertools
from pathlib import Path
def read(path):
    return {(int(r['k']),float(r['n']),int(r['j'])):r for r in csv.DictReader(open('results/'+path+'.csv'))}
def cases():
    ans=set()
    for row in Path('notes/rim.jobs').read_text().splitlines():
        if not row or row.startswith('#'):continue
        k,n,d=row.split()
        ans.update(itertools.product(map(int,k.split(',')),map(float,n.split(',')),map(int,d.split(','))))
    return ans
def main(path,partial):
    positive=read('rim_positive')
    forecast=read('rim_forecasts')
    data=[json.loads(line) for line in open(path)]
    keys={(r['k'],r['n'],r['cap']) for r in data}
    assert len(keys)==len(data) and keys<=cases() and (partial or keys==cases())
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow('k n cap beta center center_walk center_walk_power far fitted_beta far_half_beta shape_rms shape_max max_imag exact_abs exact_rel center_cap_relative far_cap_relative'.split())
    stats={}
    for r in data:
        k,n,d=r['k'],r['n'],r['cap']
        v=[complex(*z) for z in r['values']]
        assert len(v)==2*k-2
        V=[z.real for z in v]
        assert all(math.isfinite(z) for z in V)
        exact=[float(positive[k,n,j]['common_over_n']) for j in range(1,len(V)+1)] if k<=8 else None
        ab=rel=''
        if exact:
            ab=max(abs(x-y) for x,y in zip(v,exact))
            rel=max(abs(x/y-1) for x,y in zip(v,exact))
            assert ab<5e-5
        c=(V[k-2]+V[k-1])/2
        far=V[-1]
        assert c>0
        avg=lambda name:sum(float(forecast[k,n,j][name]) for j in [k-1,k])*.5
        walk=avg('abs_two') if n==2 else ''
        beta=avg('beta')
        errors=[(V[j-1]/c)/float(forecast[k,n,j]['profile'])-1 for j in range(1,len(V)+1) if 1/4<=j/(2*k-1)<=3/4]
        rms=(sum(z*z for z in errors)/len(errors))**.5
        y=stats.get((k//2,n,d)) or stats.get((k//2,n,96))
        b=f=dc=df=''
        if y:
            b=math.log2(y[0]/c)
            if far>0 and y[1]>0:f=.5*math.log2(y[1]/far)
        comp=stats.get((k,n,96))
        if comp:dc=c/comp[0]-1;df=far/comp[1]-1
        prev=stats.get((k//2,n,d)) or stats.get((k//2,n,96))
        g=avg('green');wb=math.log2(prev[2]/g)*beta if prev else ''
        stats[k,n,d]=c,far,g
        w.writerow([k,n,d,beta,c,walk,wb,far,b,f,rms,max(map(abs,errors)),max(abs(z.imag) for z in v),ab,rel,dc,df])
if __name__=='__main__':
    main('results/rim.jsonl' if len(sys.argv)<2 else sys.argv[1],'--partial' in sys.argv)
