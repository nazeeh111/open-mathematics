"""Continuum expectation test, separate from the lattice path experiment."""
from fractions import Fraction as F
from math import pi,gamma,sqrt,atan
import numpy as np
from fast_side import missing
from scipy.integrate import quad
import sys,csv
def check_angle():
    # Tilted generator L x^j = a j(j-1) x^(j-2) - (a j^2 + j) x^j.
    # Moments of density (1-x^2)^((1/a-1)/2) follow from the beta integral.
    total=0
    for k in (F(1,2),F(1),F(2),F(8,3),F(3),F(7,2),F(4)):
        a=k/8;beta=1/a-1
        assert a*beta==1-a and a*(beta-1)+(2*a-1)==0 and 2*a*beta+2*a-1==1
        moments=[F(1),F(0)]
        for j in range(2,49):
            moments.append(moments[j-2]*(j-1)/(j+1/a))
        for n in range(1,25):
            coeff={n:F(1)}
            for j in range(n,1,-2):
                coeff[j-2]=coeff[j]*a*j*(j-1)/(a*(j-2)**2+j-2-a*n*n-n)
            for p in range(n):
                assert sum(c*moments[p+i] for i,c in coeff.items())==0
                total+=1
    print(total,'exact tilted angular orthogonality checks',file=sys.stderr)
def main():
    check_angle()
    b=gamma(2/3)*gamma(5/3)/(2**(5/3)*gamma(4/3))
    limit=2*b*quad(lambda y:y**(1/3)*atan(.5/y),1,2,epsabs=1e-13)[0]
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('N h direction b expected limit relative_error'.split())
    for N in (4,8,16,32,64,128,256,512):
        h=1/N
        x,y=np.meshgrid(-.5+(np.arange(N)+.5)*h,1+(np.arange(N)+.5)*h)
        for tag,c,s in [('east',1.,0.),('north',0.,1.),('diagonal',1/sqrt(2),1/sqrt(2)),('changing',np.cos(N*x+y),np.sin(N*x+y))]:
            X=x+h*c;Y=y+h*s
            p=(1+x/np.hypot(x,y))/2;q=(1+X/np.hypot(X,Y))/2
            sig=h*h/((x-X)**2+(y+Y)**2)
            v=missing(sig)
            a=np.sqrt(p*(1-q));c=np.sqrt(q*(1-p))
            e=((a-c)**2+2*a*c*v).mean()*N**(2/3)
            if N==512:assert abs(e/limit-1)<.002
            out.writerow([N,h,tag,b,e,limit,e/limit-1]);sys.stdout.flush()
if __name__=='__main__':main()
