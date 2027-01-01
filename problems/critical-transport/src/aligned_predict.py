"""Rigorous trapping and escape by interval iteration. No elementary edge inputs."""
from sensor_predict import read,signature
from fractions import Fraction as F
import sys,csv

def threshold(v,steps=52):
    # The entries are in increasing order. Clamp only once escape is certified.
    assert 0<v[0]<v[1]<v[2]
    D=10**80
    def rounded(q,up):
        return [(D*(q*x).numerator+(q*x).denominator*up-up)//(q*x).denominator for x in v]
    def update(x,up):
        p=x[0]*x[1]*x[2]
        return [(D*a*a+p+up*(D*D-1))//(D*D) for a in x]
    def classify(q):
        a,b=rounded(q,0),rounded(q,1)
        for j in range(240):
            if b[2]**2+b[2]*D<D**2:return -1
            if a[2]>D:return 1
            a,b=update(a,0),update(b,1)
        raise ArithmeticError("increase interval precision")
    lo,hi=F(0),F(1)
    assert classify(lo)==-1 and classify(hi)==1
    for _ in range(steps):
        m=(lo+hi)/2
        if classify(m)<0:lo=m
        else:hi=m
    return lo,hi
def main():
    v,_=read()
    lo,hi=threshold(v)
    print('certified threshold',lo,hi,float(lo),float(hi),file=sys.stderr)
    q=F(round((lo+hi)*500000),1000000)
    z=[q*x for x in v]
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('q depth vertices dominant transverse avoidance d_sha t_sha a_sha'.split())
    for j in range(6):
        p=z[0]*z[1]*z[2]
        stay=z[2]**2/(z[2]**2+p)
        z=[t*t+p for t in z]
        out.writerow([q,j,9*3**j,float(z[2]),float(z[0]),float(stay),signature(z[2]),signature(z[0]),signature(stay)])
if __name__=='__main__':main()
