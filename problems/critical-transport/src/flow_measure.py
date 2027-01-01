"""Deep iterations, independent of the reduction and limiting differential equation."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import csv,subprocess,hashlib,sys,json
def pin():
    p=Path('results/flow.sha256')
    if p.exists():
        for line in p.read_text().splitlines():
            sig,file=line.split(None,1)
            assert hashlib.sha256(Path(file).read_bytes()).hexdigest()==sig
    else:
        y=json.load(open('log/flow_forecasts.json'))['output']['flow_forecasts.csv']
        assert hashlib.sha256(Path('results/flow_forecasts.csv').read_bytes()).hexdigest()==y
def run(rows):
    value=subprocess.check_output(['build/flow'],input=''.join(' '.join(map(str,q))+'\n' for q in rows),text=True)
    out=[list(map(int,s.split())) for s in value.splitlines()]
    assert len(out)==len(rows)
    for den,l,h,L,H in out:
        assert den==1<<57 and 0<=l<=h<=den and 0<=L<=H<=den
    return out
def lookup():
    for n in [256,4096,65536,1048576]:
        w=isqrt(n)
        for m in [3,6]:
            for a in [-1,0,1]:
                for v in [-1,0,1]:
                    yield (n,m,a,v),(n,m,20,v,n,20*w,22*w+5*a)
def main():
    pin()
    names,rows=zip(*lookup())
    vals=run(rows)
    write=csv.writer(sys.stdout,lineterminator='\n')
    write.writerow('N arity u4 v den plus_lo plus_hi minus_lo minus_hi'.split())
    for name,r in zip(names,vals):write.writerow([*name,*r])
if __name__=='__main__':main()
