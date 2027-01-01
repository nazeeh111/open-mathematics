import csv,subprocess,sys,math
from geometry import layout
from holdout import rows as other_rows
import numpy as np
def main():
    d=list(csv.DictReader(open('results/nesting_forecasts.csv')))
    base={(int(r['k']),r['case'],float(r['n'])):float(r['vacuum']) for r in csv.DictReader(open('results/loops.csv'))}
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case n vacuum terms mean mean_drop void_ratio half_ratio alternating common'.split()+['p'+str(i) for i in range(9)]+['both'+str(i) for i in range(9)])
    A={}
    with subprocess.Popen(['build/loops'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        for row in d:
            k,c,n=int(row['k']),row['case'],float(row['n'])
            r=list(other_rows(k,c)) if c in ('wall','twowalls') else layout(k,c)[-1]
            assert r==r[::-1]
            print(k,n,*[v for two in r[:2*k] for v in two],file=p.stdin,flush=True)
            z,terms,*vals=map(float,p.stdout.readline().split())
            N=np.arange(9);P=np.array(vals[:9]);J=np.array(vals[9:])
            assert abs(sum(P)-1)<1e-11 and abs(sum(J)-1)<1e-11
            mu=P@N;Z=P[0];H=P@(2.**(-N));M=P@((-1.)**N)
            if n==1:assert abs(M-float(row['magnet']))<2e-11,(M,row)
            if (k,c,n) in base:assert abs(z/base[k,c,n]-1)<2e-10
            if c=='full':A[k,n]=mu,Z,H
            a,b,h=A[k,n]
            out.writerow([k,c,n,z,int(terms),mu,a-mu,Z/b,H/h,M,J@N if c=='full' else '',*P,*(J if c=='full' else ['']*9)])
            sys.stdout.flush()
        p.stdin.close();assert p.wait()==0
if __name__=='__main__':main()
