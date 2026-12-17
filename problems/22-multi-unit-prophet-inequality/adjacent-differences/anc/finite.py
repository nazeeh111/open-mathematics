"""Adjacent differences, directly bounding the two original infima.

Input is the integer trial table of two-choice-kernel/anc/inputs.txt.
Uses Proposition 2.1 of that paper with independent affine interpolation.
"""
from fractions import Fraction as F
from pathlib import Path
import sys


def check(t):
    if not t:
        raise ArithmeticError("invalid finite check")


def limits(row):
    n, _, d, *items = map(int,row.split())
    M=n-2
    check(3<=n<=1024 and len(items)==8*M)
    scale=10**16
    denom=scale**n
    table = {i:z for i,z in zip(items[::4],items[2::4])}
    check(set(table)==set(range(1,2*M+1)) and table[2*M]==scale)
    # L_i(p/scale) = (A + B p) / scale^2.
    forms=[(d*scale,0)]
    for i in range(1,2*M+1):
        a = 0 if i<=M else table[i-M]
        b = d if i==1 else 2*d if i==M+1 else table[i-1]
        forms.append(((table[i]-b)*scale,b-a))

    def value(p):
        return min(a+b*p for a,b in forms)

    # Integrate the chord below the envelope on every interval.
    # Above: the chosen line integrates to a linear form in the
    # unknown optimal array. Its free entries are between zero and one.
    coeff=[0]*(2*M+1)
    left=0
    vleft=value(0)
    last,lastx=n*denom,2*denom
    accum=0
    unit=10**22
    for i,p in list(zip(items[::4],items[1::4]))+[(0,scale)]:
        check(left<=p<=scale)
        if left==p:
            continue
        a=scale-p
        b=a**M
        prob=n*scale*(scale+M*p)*b
        moment=(2*scale**2 + 2*M*p*scale + M*(M+1)*p*p)*b
        w,x=last-prob,lastx-moment
        check(0<=x<=w and left*w<=scale*x<=p*w)
        coeff[i]+=w
        if i:
            if i>M:
                coeff[i-M]-=x
            if i in (1,M+1):
                coeff[0]-=(w-x)*(1 if i==1 else 2)
            else:
                coeff[i-1]-=w-x
        v=value(p)
        a0,a1=p*w-scale*x,scale*x-left*w
        accum+=unit*(a0*vleft+a1*v)//((p-left)*denom*scale**2)
        left,vleft,last,lastx=p,v,prob,moment
    up=coeff[2*M]+sum(max(0,x) for x in coeff[:2*M])
    check(accum>=unit and up*unit>=accum*denom)
    return n,(F(denom,up),F(unit,accum))


def main(path):
    values={}
    for row in Path(path).read_text().splitlines():
        n,v=limits(row)
        check(n not in values)
        values[n]=v
    drops={}
    for n in sorted(values):
        if n+1 in values:
            x,y=values[n]
            z,t=values[n+1]
            l=n*(n+1)*(x-t)
            u=n*(n+1)*(y-z)
            check(l<=u and l>0)
            drops[n]=(l,u)
            if n<=40 or n in (50,64,96,100,104,120,150,180,200,240,250,254):
                print(n, l*10**8//1, -((-u*10**8)//1),flush=True)
    for n,d in enumerate([26976,28428,27975,26873,27944],5):
        lo,hi=drops[n]
        check(F(d,100000)<lo<=hi<F(d+1,100000))
    print('Strict local maximum at 6 and strict local minimum at 8 verified.')
    print('Horizon count',len(values),'drop count',len(drops))


if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('six.txt'))
