"""Analytical continuum function for labels +/-1. Does not access sampled loops."""
import math,csv,sys
from scipy.optimize import brentq
NS=(.5,1.,1.5,2.)
def pressure(n,s):
    theta=math.acos(n/2)
    kappa=4/(1+theta/math.pi)
    y=(n/2)*math.cosh(s)
    return (theta**2+(math.acosh(y)**2 if y>1 else -math.acos(y)**2))*kappa/(8*math.pi**2)
def rate(n):
    theta=math.acos(n/2)
    return n*(theta/math.sin(theta) if theta else 1.)/(2*math.pi**2*(1+theta/math.pi))
def fourth(n):
    t=math.acos(n/2)
    if t==0.:return 0.
    return rate(n)*(3*(1/math.sin(t)**2-1/(t*math.tan(t)))-2)
def infer(v):
    if not 0<v<=1/math.pi**2:return None
    return brentq(lambda n:rate(n)-v,0.,2.)
def table():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('n kappa variance cumulant4 s1 s2 s3'.split())
    for n in NS:
        out.writerow([n,4/(1+math.acos(n/2)/math.pi),rate(n),fourth(n),*[pressure(n,s) for s in (1,2,3)]])
if __name__=='__main__':table()
