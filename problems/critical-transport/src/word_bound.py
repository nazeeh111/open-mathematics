"""A second computation for all subsets with centered endpoints.
Enclose the mixed predictor and total variation using integer residuals, parity, independent deletions.
"""
from word_layout import request,geometry
from certify import green_bound
import csv,sys,math,subprocess
from fractions import Fraction as F
from pathlib import Path
from word_exact import inversion
den=10**20
def interval(a,b):
    return (math.floor(a*den),math.ceil(b*den))
def root(y,p):
    n,d=y.numerator*den**p,y.denominator
    l,r=0,2*den
    while l+1<r:
        m=(l+r)//2
        if m**p*d<=n:l=m
        else:r=m
    assert d*l**p<=n<d*r**p
    return l,r
def run(k):
    rows=list(csv.DictReader(open("results/words.csv")))
    pred=list(csv.DictReader(open("results/word_forecasts.csv")))
    Z=[r for r in rows if r['k']==str(k) and r['shift']=='0']
    P=[r for r in pred if r['k']==str(k) and r['shift']=='0']
    assert [int(r['mask']) for r in Z]==[int(r['mask']) for r in P]==list(range(256))
    pick=list(range(16))+[i*16 for i in range(16)]
    task=str(k)+'\n'+''.join(request(k,0,i)+'\n' for i in pick)
    raw=subprocess.check_output(['build/avoid_all'],input=task,text=True).splitlines()
    assert len(raw)==256
    calc=[]
    for i,row in enumerate(raw):
        m,b,y=row.split()
        assert (int(m),int(b))==(k,i)
        calc.append(F(y))
    test=max(abs(x/calc[0]/F(z['avoid'])-1) for x,z in zip(calc,Z))
    assert test<F(1,10**10),test
    print('positive trace check',k,float(test),file=sys.stderr,flush=True)
    kj=''.join(request(k,0,i)+'\n' for i in range(256))
    parity=subprocess.check_output(['build/parity'],input=kj,text=True).splitlines()
    assert len(parity)==256
    W=[]
    for i in range(256):
        x,r,q=green_bound(*geometry(k,0,i),4*k-1)
        W.append((F(x-r,q),F(x+r,q)))
    # See the operation counts in the paper. Safety factors here are deliberately loose.
    a=F(1,10**12)
    b=F(1,10**9)
    m=[F(x) for x in parity]
    A=[];B=[]
    for i in range(256):
        low=(m[i]/m[0]*(1-a))**3*W[i][0]/W[0][1]
        high=(m[i]/m[0]*(1+a))**3*W[i][1]/W[0][0]
        A.append((root(low,4)[0],root(high,4)[1]) if i else (den,den))
        B.append(interval(calc[i]/calc[0]*(1-b),calc[i]/calc[0]*(1+b)) if i else (den,den))
    # Direct hit words give much narrower intervals than differences of 256 post-deletion sums.
    U=[F(z['mass']) for z in Z];T=sum(U)
    V=[interval(y/T*(1-b),y/T*(1+b)) for y in U]
    W=inversion(A);Y=inversion(B)
    assert all(a>0 for a,b in W)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k mask den joint_lo joint_hi direct_lo direct_hi inverted_lo inverted_hi'.split())
    for i,((aa,ab),(ba,bb),(da,db)) in enumerate(zip(W,V,Y)):
        assert aa<=F(P[i]['joint'])*den<=ab
        assert da<=bb and ba<=db
        out.writerow([k,i,den,aa,ab,ba,bb,da,db])
    def ranks(v):return [i for i,(a,b) in enumerate(v) if b>=max(k[0] for k in v)]
    for v in (V,Y):
        l=sum(max(0,c-b,a-d) for (a,b),(c,d) in zip(W,v))
        r=sum(max(abs(d-a),abs(c-b)) for (a,b),(c,d) in zip(W,v))
        print('distance between',l/(2*den),r/(2*den),'possible top patterns',ranks(W),ranks(v),file=sys.stderr)
        if k==8:
            assert ranks(v)==ranks(W)==[42,84]
            assert F(479,100000)<F(l,2*den)<F(r,2*den)<F(481,100000)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 8)
