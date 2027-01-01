"""Score the unmodified predictions at both caps. Keep the sensitivity diagnostic separate."""
import csv,math,sys,itertools,json
from pathlib import Path
def read(name):
    v=[json.loads(t) for t in Path('results/'+name+'.jsonl').read_text().splitlines()]
    a={(x['k'],x['n'],x['cap']):x for x in v}
    assert len(a)==len(v)
    return a
def main():
    rows=list(csv.DictReader(open('results/doubling_forecasts.csv')))
    F={(float(t['n']),int(t['cap']),int(t['j'])):t for t in rows}
    A=read('doubling_test')
    weights=sorted({n for n,d,j in F})
    assert len(weights)==3
    assert set(A)==set(itertools.product([20,40],weights,[128,192]))
    assert len(rows)==len(F)==468 and set(F)==set(itertools.product(weights,[128,192],range(1,79)))
    out=csv.writer(sys.stdout,lineterminator='\n')
    targets=['leading','walk','shifted_walk','shifted_two']
    out.writerow('n cap k20 k40 ratio slope'.split()+targets+'walk_rms walk_max two_rms two_max negative max_imag cap_change'.split())
    for n in weights:
        for d in [128,192]:
            a,b=[A[k,n,d]['values'] for k in (20,40)]
            assert len(a)==38 and len(b)==78
            center=lambda x:math.fsum(y[0] for y in x[len(x)//2-1:len(x)//2+1])/2
            ratio=center(b)/center(a)
            if d==128:base=ratio
            slopes=[math.log2(ratio/float(F[n,d,1][t])) for t in targets]
            shapes=[]
            for t in ['walk_profile','two_profile']:
                errors=[y[0]/center(b)/float(F[n,d,j][t])-1 for j,y in enumerate(b,1) if 1/4<=j/79<=3/4]
                assert len(errors)==40
                shapes.extend([math.sqrt(math.fsum(x*x for x in errors)/len(errors)),max(map(abs,errors))])
            out.writerow([n,d,center(a),center(b),ratio,-math.log2(ratio),*slopes,*shapes,sum(x<=0 for x,y in a+b),
                          max(abs(y) for x,y in a+b),math.log2(ratio/base) if d==192 else ''])
if __name__=='__main__':main()
