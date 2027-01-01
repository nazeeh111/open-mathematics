"""Audit the harmonic and side formulas with independent scalar quadrature and small geometries."""
from math import pi,sin,sqrt,exp,atan2,acos,isclose
from scipy.integrate import quad
from scipy.special import hyp2f1,beta
from side_predict import solve
import csv
def near(x,y):assert isclose(x,y,rel_tol=1e-10,abs_tol=1e-12),(x,y)
def main():
    # For κ=8/3 the integral form of the SLE probability reduces to a sine square.
    for j in range(1,101):
        t=j*pi/100
        near(quad(sin,0,t)[0]/2,sin(t/2)**2)
    # Euler representation with algebraic endpoint weights uses a different numerical routine.
    rows=list(csv.DictReader(open('results/side_forecasts.csv')))
    for v in rows[::17]:
        s=float(v['sigma'])
        val,error=quad(lambda x:1/(1-(1-s)*x),0,1,weight='alg',wvar=(1/3,-2/3),epsabs=1e-12,epsrel=1e-12)
        near(1-s*val/beta(4/3,1/3),float(v['rho']))
    a={(int(v['mask']),int(v['shift']),v['pair']):v for v in rows if v['k']=='4'}
    for m in (0,1,11,66,85,116,255):
        for (j,s),w in solve(4,m):
            for c,d in zip('u v green sigma rho p q both'.split(),w):
                near(float(a[m,j,s][c]),d)
    # Exact right/left symmetry when simultaneously rotating the two endpoints in the centered box.
    for r in rows:
        if r['shift']=='0' and r['k']=='4':
            h=int(f"{int(r['mask']):08b}"[::-1],2)
            u=a[h,0,r['pair']]
            near(float(r['p'])+float(u['q']),1.)
            near(float(r['rho']),float(u['rho']))
    print('100 angle integrals,',len(rows[::17]),'Euler integrals, 63 fresh predictions and 768 rotations passed')
if __name__=='__main__':main()
