"""Reordering tests. Use binary powering on three Taylor coefficients, all rational.
There is no root finding and no expansion of an exponentially long strip.
"""
from fractions import Fraction as F
import math,sys,csv

one=(F(1),F(0),F(0));zero=(F(0),)*3
I=(one,zero,zero,one)
def plus(p,q):
    return tuple(a+b for a,b in zip(p,q))
def mul(p,q):
    a,b,c=p;d,e,f=q
    return a*d,a*e+b*d,a*f+b*e+c*d
def combine(A,B):
    # Apply A after B to the pair P_j and P_j-P_{j-1}.
    a,b,c,d=A;e,f,g,h=B
    return (plus(mul(a,e),mul(b,g)),plus(mul(a,f),mul(b,h)),
            plus(mul(c,e),mul(d,g)),plus(mul(c,f),mul(d,h)))
def power(A,n):
    assert n>=0
    y=I
    while n:
        if n%2:y=combine(A,y)
        n//=2
        if n:A=combine(A,A)
    return y
def step(t):
    rho={'+':F(4),'-':F(1,4),'0':F(0)}[t]
    v=(rho,-rho,F(0));a=(F(0),F(5),F(0))
    return (plus(one,a),v,a,v)
def packed(pieces):
    A=step('0')
    for word,n in pieces:
        u=I
        for c in word:u=combine(step(c),u)
        A=combine(power(u,n),A)
    return A[0]
def explicit(pieces):
    a=b=da=db=F(0)
    w='0'+''.join(word*n for word,n in pieces)
    for c in w:
        r=F(4) if c=='+' else F(1,4) if c=='-' else F(0)
        da,db=5+r*da,5*a+r*(db-da)
        a+=da;b+=db
    return (F(1),a,b)
def position(h,block):
    m=sum(len(w)*j for w,j in block)
    assert m<=h-1 and m%2==0 and sum((w.count('+')-w.count('-'))*j for w,j in block)==0
    p=(h-1-m)//4
    return [('+-',p)]+block+[('+-',(h-1-m)//2-p)],m
def ordinary(N,n):
    return position(4**N+1,[('+',n),('-',n)])
def program(N,k,weights,chi=1):
    assert k==len(weights) and k>=2
    g=math.ceil((2*(chi-1)*N+math.isqrt(N-1)+1)/(k-1))
    w=g*(k-1);u=math.isqrt(N-1)+1
    c=[F(125,64)]+[F(125,12)]*(k-2)+[F(125,16)]
    ell=[int(u*v/a) for v,a in zip(weights,c)]
    arr=[];r=0
    for j in range(k-1):
        peak=N+w-j*g
        valley=-N-(j+1)*g
        arr.extend([('+',peak-r),('-+',ell[j]),('-',peak-valley)])
        r=valley
    arr.extend([('+-',ell[-1]),('+',-r)])
    return position(4**N+1,arr)
def stats(n,seq):
    h=4**n+1
    x,a,b=packed(seq)
    if n<=6:assert (x,a,b)==explicit(seq)
    assert x==1 and a>0 and b>0
    variance=h+2*a
    C=(a*a-2*b)/(variance*variance)
    assert 0<C<F(1,4)
    return variance,C
def fmt(q):return f'{float(q):.12g}'
def exact(n,rule):
    # Constants predicted before the comparison. C is a dimensionless shape statistic.
    if rule in ('base','short'):return F(125,16),F(1,6)
    if rule=='threshold':return F(625,48),F(9,50)
    if rule=='long':return F(125,24),F(1,4)
    raise ValueError(rule)
def main():
    if not __debug__:raise RuntimeError('need assertions')
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('N rows case block variance_axis scaled_variance V_limit C C_limit abs_err_C'.split())
    for n in (4,6,8,12,16,24,32,64):
        h=4**n+1
        for label,t in (('base',0),('short',n//2),('threshold',n),('long',2*n)):
            seq,m=ordinary(n,t)
            v,c=stats(n,seq);v0,c0=exact(n,label)
            scale=h*4**t if label=='long' else h*h
            out.writerow([n,h,label,m,'h*4^n' if label=='long' else 'h^2',fmt(v/scale),fmt(v0),fmt(c),fmt(c0),fmt(abs(c-c0))])
    for n in (6,12,24,64,144,256,484):
        h=4**n+1
        # Common rescaling of all weights has no effect after standardizing.
        for label,ws in [('two',(125,125)),('three',(125,250,500)),('four',(125,500,250,125))]:
            seq,m=program(n,len(ws),ws)
            v,c=stats(n,seq)
            c0=F(sum(x*x for x in ws),4*sum(ws)**2)
            ratio=(math.log2(v.numerator)-math.log2(v.denominator))/(2*math.log2(h))
            out.writerow([n,h,label,m,'log_sd/log_h',fmt(ratio),'1',fmt(c),fmt(c0),fmt(abs(c-c0))])
if __name__=='__main__':main()
