"""Freeze six size/profile forecasts per parameter from the G kernel and the n=2 ensemble."""
import csv,json,math,sys
from rim_predict import green
from pathlib import Path
from fractions import Fraction as F
def read(name):
    v=[json.loads(t) for t in Path('results/'+name+'.jsonl').read_text().splitlines()]
    a={(x['k'],x['n'],x['cap']):x for x in v}
    assert len(a)==len(v)
    return a
def X(A,k,n,c):
    a=[t[0] for t in A[k,n,c]['values']]
    assert min(a)>0 and len(a)==2*k-2
    return a
def center(a):
    assert len(a)%2==0
    i=len(a)//2
    return (a[i-1]+a[i])/2
def weights():
    a=[float(n) for n in Path('notes/doubling-test.jobs').read_text().split()[1].split(',')]
    for n,b in zip(a,[F(13,7),F(3,2),F(9,7)],strict=True):
        assert abs(n-2*math.cos(math.pi*float(b-1)/2))<2e-15
        yield n,float(b)
def main():
    A=read('doubling_base')
    assert set(A)=={(k,2.,d) for d in [128,192] for k in [20,40]}
    g=green(40)
    w=center(g)/center(green(20))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('n beta cap j leading walk shifted_walk shifted_two walk_profile two_profile'.split())
    for d in [128,192]:
        v=X(A,40,2.,d)
        u=center(v)/center(X(A,20,2.,d))
        for n,b in weights():
            V=[y**b for y in v];W=g**b
            for j in range(len(v)):
                out.writerow([n,b,d,j+1,2**(-b),w**b,w*2**(1-b),u*2**(1-b),W[j]/center(W),V[j]/center(V)])
if __name__=='__main__':main()
