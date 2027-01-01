"""Outward bounds for scaling errors, comparing both tables with a single prediction."""
from fractions import Fraction as F
import sys,csv
from math import isqrt
from collections import defaultdict
def main():
    refs={(r['u4'],r['v']):r for r in csv.DictReader(open('results/flow_forecasts.csv'))}
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('N arity u4 v den scaled_lo scaled_hi prediction_lo prediction_hi relative_lo relative_hi'.split())
    S=10**14
    comparisons=defaultdict(list);d=defaultdict(list)
    for r in csv.DictReader(open('results/flow.csv')):
        n,m=int(r['N']),int(r['arity'])
        f=isqrt(isqrt(n));assert f**4==n
        lo,hi=[F(f*(int(r['plus_'+s])+int(r['minus_'+s])),2*int(r['den'])) for s in ['lo','hi']]
        p=refs[r['u4'],r['v']]
        a,b=[F(int(p[c]),int(p['den'])) for c in ['lower','upper']]
        vals=[]
        for l,h in [(lo,hi),(a,b),(lo/b-1,hi/a-1)]:vals.extend([(l*S).__floor__(),(h*S).__ceil__()])
        out.writerow([n,m,r['u4'],r['v'],S,*vals])
        comparisons[n,m].append(max(abs(vals[-2]),abs(vals[-1]))/S)
        d[n,r['u4'],r['v']].append((lo,hi))
    for n in [256,4096,65536,1048576]:
        gap=max(max(abs(l1-h2),abs(h1-l2)) for (N,a,b),[(l1,h1),(l2,h2)] in d.items() if N==n)
        print(n,'max |relative|',*[max(comparisons[n,m]) for m in [3,6]],'max scaled gap',float(gap),file=sys.stderr)
if __name__=='__main__':main()
