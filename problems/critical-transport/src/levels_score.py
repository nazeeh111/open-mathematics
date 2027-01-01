"""Total variation for the frozen trials, with exact decimal renormalization.
Integer products and common denominators throughout. No FFT in the scoring path.
"""
import argparse,csv,sys,hashlib
from pathlib import Path
from math import comb
from fractions import Fraction as F
from arch_poly import ceild

names=('blend','walk','magnet','total','power')
scale=10**22
def exact(x,d):
    u=F(x)*d
    if u.denominator!=1:raise ValueError('decimal grid too coarse')
    return u.numerator
def number(n,d,up=False,places=19):
    a=n*10**places
    u=ceild(a,d) if up else a//d
    assert u>=0 and d>0
    return f'{u//10**places}.{u%10**places:0{places}d}'
def pair(a,b,d,places=19):
    assert 0<=a<=b<=d
    return number(a,d,False,places),number(b,d,True,places)
def rows(path):
    with open(path,newline='') as f:return list(csv.DictReader(f))
def pins():
    for line in Path('results/levels.sha256').read_text().splitlines():
        h,name=line.split(None,1)
        if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=h:raise ValueError(name)
def readmeasures(path,n):
    mass=[(scale,scale)]
    for row in rows(path):
        assert int(row['height'])==len(mass)
        l,u=[exact(row['B_'+k],scale) for k in ('lo','hi')]
        assert 0<l<u<mass[-1][0] and u-l==1
        mass.append((l,u))
    assert len(mass)>n
    def check(table,h,subset):
        for z in rows(table):
            if not subset(z):continue
            i=int(z[h])
            if i>=len(mass):continue
            lo,hi=mass[i]
            a,b=F(z['B_lo']),F(z['B_hi'])
            assert max(F(lo,scale),a)<=min(F(hi,scale),b),(table,i)
            if table.endswith('strip_bounds.csv'):
                assert a<F(lo,scale)<F(hi,scale)<b
    check('results/strip_bounds.csv','rows',lambda z:True)
    check('results/angle_mass.csv','rows',lambda z:z['case']=='regular')
    check('results/neighbors.csv','rows',lambda z:True)
    return mass
def calculate(n,table,mass,law):
    rows0=[row for row in table if int(row['height'])==n]
    coords=[(int(row['lower']),int(row['upper'])) for row in rows0]
    assert coords==[(i,j) for i in range(1,n) for j in range(i+1,n)]
    event=[i<=n//4 and j>=3*n//4 for i,j in coords]
    def products(idx):
        return [mass[i][idx]*mass[j-i][idx]*mass[n-j][idx] for i,j in coords]
    a,b=products(0),products(1)
    L=sum(a);U=sum(b);den=L*U
    assert 0<L<U
    actual=[(x*L,y*U) for x,y in zip(a,b,strict=True)]
    assert all(0<x<=y<=den for x,y in actual)
    al=sum(t[0] for t,e in zip(actual,event,strict=True) if e)
    au=sum(t[1] for t,e in zip(actual,event,strict=True) if e)
    retained=pair(L*mass[n][0],U*mass[n][1],scale**2*comb(n-1,2)*mass[n][0]*mass[n][1])
    if law:
        for (i,j),(x,y) in zip(coords,actual,strict=True):
            law.writerow([n,i,j,*pair(x,y,den,26)])
    for name in names:
        k=[exact(z[name],10**38) for z in rows0]
        T=sum(k)
        assert min(k)>0 and abs(T-10**38)<10**26
        err0=err1=single=0
        for v,(x,y) in zip(k,actual,strict=True):
            u=v*den-x*T;w=v*den-y*T
            assert u>=w
            err0+=max(0,w,-u)
            err1+=max(u,-w)
            single=max(single,u,-w)
        assert (err1-err0)*10**17<2*den*T
        target=sum(t for t,e in zip(k,event,strict=True) if e)
        scores=pair(err0,err1,2*den*T)
        forecast=pair(target,target,T)
        status='control'
        if n==128 and name=='blend':
            status='pass' if err1*200<2*den*T else ('miss' if err0*200>=2*den*T else 'unresolved')
        yield [n,name,len(coords),*scores,*forecast,*pair(al,au,den),*retained,number(single,den*T,True),status]

def main():
    if not __debug__:raise RuntimeError('assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('--mass',default='results/level_masses.csv')
    p.add_argument('--through',type=int,choices=(32,64,128),default=128)
    p.add_argument('--law',action='store_true')
    args=p.parse_args()
    pins()
    mass=readmeasures(args.mass,args.through)
    table=rows('results/level_forecasts.csv')
    assert len(table)==10419
    w=csv.writer(sys.stdout,lineterminator='\n')
    if args.law:w.writerow(['height','lower','upper','polymer_lo','polymer_hi'])
    else:w.writerow(['height','rule','pairs','TV_lo','TV_hi','outer_forecast_lo','outer_forecast_hi',
                    'outer_polymer_lo','outer_polymer_hi','retention_lo','retention_hi','single_error_hi','target'])
    for n in [32,64,128]:
        if n<=args.through:
            for z in calculate(n,table,mass,w if args.law else None):
                if not args.law:w.writerow(z)
if __name__=='__main__':main()
