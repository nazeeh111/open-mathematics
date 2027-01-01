"""Locate a first size crossing. No analytic critical point is passed to the search."""
import csv,sys,math
from spectrum import Engine
from scipy.optimize import brentq
def run():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('n small large status x_est h_est thermal_est tested_points'.split())
    with Engine() as e:
        for n in (0.,.5,1.,1.5,2.):
            for i,j in ((4,6),(5,7),(6,8),(7,9),(8,10),(9,11)):
                cache={}
                def gap(k,x):
                    if (k,x) not in cache:
                        rates=[]
                        for l in (0,1):
                            r=e.run(k,l,n,x,2e-11,480)
                            assert r[7]/r[6]<1.0000000001, r
                            rates.append(math.sqrt(r[6]*r[7]))
                        cache[k,x]=k*math.log(rates[0]/rates[1])/(math.sqrt(3)*math.pi)
                    return cache[k,x]
                def diff(x):return gap(j,x)-gap(i,x)
                left=.40; f=diff(left)
                for z in range(44,89,4):
                    right=z/100
                    y=diff(right)
                    if f>=0 and y<=0:
                        x=brentq(diff,left,right,xtol=2e-9)
                        def d(k):return (gap(k,x+2e-5)-gap(k,x-2e-5))/4e-5
                        exponent=math.log(d(j)/d(i))/math.log(j/i)
                        out.writerow([n,i,j,'bracketed',x,gap(j,x),exponent,len(cache)])
                        break
                    f=y;left=right
                else:out.writerow([n,i,j,'no crossing','','','',len(cache)])
                sys.stdout.flush()
if __name__=='__main__':run()
