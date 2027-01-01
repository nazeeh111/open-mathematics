"""This stage has no graph fixture or path routine as input."""
from fractions import Fraction as F
from hashlib import sha256
import csv,json,sys

def signature(x):
    if x is None:return ''
    return sha256((format(x.numerator,'x')+'/'+format(x.denominator,'x')).encode()).hexdigest()

def read():
    d={k:F(v) for k,v in json.load(open('results/sensors.json')).items()}
    scale=1+F(27,2)*d['return3']
    return tuple(d[key]*scale for key in ('01','02','12')),scale
def tile(q,t):
    a,b,c=t
    return q*q*a*b*(1+q*c)
def bracket(t):
    lo,hi=F(0),F(1)
    def f(q):
        y=tile(q,t)
        return y*y+y-1
    assert f(lo)<0<f(hi)
    for _ in range(60):
        m=(lo+hi)/2
        if f(m)<0:lo=m
        else:hi=m
    assert f(lo)<0<f(hi)
    return lo,hi
def predict():
    t,scale=read()
    l,r=bracket(t)
    print('response',t,'root interval',l,r,'q',float(l),'without walk correction',float(l*scale),file=sys.stderr)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('q depth vertices chord visit_mean avoidance chord_sha mean_sha avoid_sha'.split())
    for d in (-1,0,1):
        q=F(round((l+r)*500000)+d*20000,1000000)
        T=tile(q,t)
        mu=2+q*t[2]/(1+q*t[2]); ratio=None
        for j in range(6):
            out.writerow([q,j,9*3**j,float(T),float(mu),float(ratio) if ratio is not None else '',
                          signature(T),signature(mu),signature(ratio)])
            ratio=1/(1+T)
            mu*=2+T/(1+T)
            T=T*T*(1+T)
if __name__=='__main__':predict()
