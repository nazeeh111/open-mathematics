"""Chebyshev pressure collisions. Re-evaluate by solving the two implicit equations separately."""
from math import pi,acos,acosh,cos,cosh,sqrt
from fractions import Fraction as F
import csv,sys
import numpy as np
from numpy.polynomial import Polynomial as Pol
from scipy.optimize import brentq
def rows():
    for P,Q in ((4,3),(5,4),(7,5),(8,7),(13,9)):
        a0=pi*(P-Q)/(P*Q)
        a=.94 if P==4 else .5*(cos(pi/(2*P))+cos(a0))
        assert cos(pi/(2*P))<a<cos(a0)
        for j,k in ((P,F(4*Q,P)),(Q,F(4*P,Q))):
            z=Pol([a,cos(a0)-a])
            poly=Pol([1.])
            for l in range(1,j+1):poly*=z-cos((2*l-1)*pi/(2*j))
            C=poly.coef/sum(poly.coef)
            assert min(C)>0 and abs(sum(C)-1)<1.e-13
            th=pi*abs(1-4/float(k));c=8*pi*pi/float(k)
            for s in (.1,.5,1.,1.5,2.,3.,4.):
                M=sum(u*cosh(s)**i for i,u in enumerate(C))
                def diff(p):
                    v=th*th-c*p
                    return M*cos(th)-(cos(sqrt(v)) if v>=0 else cosh(sqrt(-v)))
                y=brentq(diff,0,12,xtol=1.e-14)
                r=z(cosh(s))
                theory=(a0*a0+(acosh(r)**2 if r>1 else -acos(r)**2))*P*Q/(2*pi*pi)
                assert abs(y-theory)<1e-12
                yield (P,Q,j,str(k),a,s,M,y,theory,abs(y-theory))
if __name__=='__main__':
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('P Q j kappa a s label_mgf measured closed_form absolute_difference'.split())
    out.writerows(rows())
