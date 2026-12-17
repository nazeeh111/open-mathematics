"""Independent check of the Gaussian upper test.

Binary integer convolution at a different mass precision, symmetric
transitions, telescoping survival sums for calls and alternating series
for normal integrals. Uses only the controller table from the article.
"""
from pathlib import Path
import json
from fractions import Fraction as Q
from math import isqrt, factorial


def need(condition):
    if not condition:
        raise ArithmeticError('independent upper check failed')


D=10**18
H=10**82
B=512
L=2560
A=80000
base=1<<128
need(D*D<base)
# The endpoints follow by a direct Machin calculation.
def sum_at(n,x):
    return sum(Q((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(n))


pl=16*sum_at(70,5)-4*sum_at(71,239)
pu=16*sum_at(71,5)-4*sum_at(70,239)
need(3<pl<pu<4)


def normal(v,j):
    # C_v(j)=sqrt(v/(2*pi))*(exp(-q)+2q*integral_0^1 exp(-q*x^2)dx)-j/2.
    q=Q(j*j,2*v)
    need(0<=q<48)
    n=280
    x,y=q.numerator,q.denominator
    # Start the backward Horner recurrence with the degree-n coefficient.
    def series(s):
        a=H//(1+n*s)
        b=a+1
        for i in range(n,0,-1):
            t=H//(1+(i-1)*s)
            a,b=t-(b*x+i*y-1)//(i*y),t+1-(a*x)//(i*y)
        return Q(a-1,H),Q(b,H)
    e,f=series(0)
    g,h=series(2)
    r=isqrt((v*H*H/(2*pu))//1)
    s=isqrt((v*H*H/(2*pl))//1)+1
    low=Q(r,H)*(e+2*q*g)-j/2
    high=Q(s,H)*(f+2*q*h)-j/2
    need(0<low<=high and high-low<Q(1,10**39))
    return low,high


def kernel():
    C=[normal(Q(B),Q(i)) for i in range(218)]
    R=[(1+2*(C[1][0]-C[0][1]))*D]+[
        (C[i-1][0]+C[i+1][0]-2*C[i][1])*D for i in range(1,217)]
    w=[max(0,x//1) for x in R]
    w=w[:0:-1]+w
    need(0<=D-sum(w)<=500)
    return w


def packed(a):
    return int.from_bytes(b''.join(t.to_bytes(16,'little') for t in a),'little')


def run():
    need(48**281*H<factorial(281))
    q=kernel()
    skip=len(q)//2
    mult=packed(q)
    print('kernel length',len(q),'lost',D-sum(q),flush=True)
    plan=json.loads((Path(__file__).resolve().parents[1]/'anc/controller.json').read_bytes())
    rows=plan['actions']
    need(len(rows)==B and plan['T']==B and plan['units']==10000 and plan['step']==64)
    w=[D]+[0]*L
    # w[j] is mass of a single state, j >= 0.
    player=[0]*(4*A+1)
    for i,row in enumerate(rows):
        need(len(row)==321 and not row[0] and all(type(x)==int and 0<=x<=40000 for x in row))
        p=[0]*(2*L+1)
        for x,v in enumerate(w):
            if v==0:
                continue
            pos,r=divmod(x,8)
            val=8*row[pos]
            if r:
                val+=r*(row[pos+1]-row[pos])
            player[val]+=v if x else 0
            lo,rest=divmod(val,A)
            for adj,k in ((lo,A-rest),(lo+1,rest)):
                if not k:
                    continue
                amt=v*k//A
                ix=x-adj
                need(abs(ix)<=L)
                p[L+ix]+=amt
                if x:
                    p[L-ix]+=amt
        need(sum(p)<=D and p==p[::-1])
        raw=(packed(p)*mult).to_bytes((len(p)+len(q)-1)*16,'little')
        w=[int.from_bytes(raw[16*k:16*(k+1)],'little')//D
           for k in range(skip+L,skip+2*L+1)]
        if (i+1)%128==0:
            print(i+1,'lost',D-2*sum(w)+w[0],flush=True)
    missing=Q(D-2*sum(w)+w[0],D)
    need(0<=missing<Q(1,10**8))
    positive=Q(sum(i*t for i,t in enumerate(w)),D*B)
    worst=Q(-1)
    total=count=0
    for i in range(4*A,-1,-1):
        if i%400==0:
            normal_call=normal(Q(1),Q(i,A))[0]
            worst=max(worst,Q(total,D*B*A)+2*missing-normal_call)
        count+=player[i]
        total+=count
    extra=normal(Q(1),Q(6))[1]+12*missing
    upper=positive+extra+worst+Q(1,800000)
    need(upper<Q(63,400))
    for name,x in zip(('terminal','loss','excess','total'),(positive,extra,worst,upper)):
        print(name,'ceiling at 1e-10',-((-x*10**10)//1))
    print('Strict upper bound independently checked.')


if __name__=='__main__':
    run()
