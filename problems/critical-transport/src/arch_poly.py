"""Certified return-arch moments via the missing fourth harmonics.
All coefficients are balls of integers at a common binary exponent. No external modules.
Input: the monic polynomial formula (32), (36), (37) in the cited strip paper.
The matrix uses z -> -z so the factors have positive coefficients before 1-z^2.
"""
import sys,math,csv
from math import isqrt
from fractions import Fraction as F
def ceild(a,b):return -(-a//b)
def quotient(x,y,q):
    a,b=x;c,d=y
    if abs(c)<=d:raise ArithmeticError('zero may be in pivot')
    h=(a<<q)//c
    # |(a+e)2^q - h(c+f)| <= |a2^q-hc|+b2^q+|h|d.
    return h,ceild(abs((a<<q)-h*c)+(b<<q)+abs(h)*d,abs(c)-d)
def product(x,y,q):
    a,b=x;c,d=y
    return (a*c)>>q,((abs(a)*d+(abs(c)+d)*b)>>q)+2
def subtract(x,y):
    return x[0]-y[0],x[1]+y[1]
def root(x,q):
    a,b=x
    lo=isqrt((a-b)<<q);hi=isqrt((a+b)<<q)+1
    return (lo+hi)//2,(hi-lo+1)//2
def coeff(n,q):
    one=1<<q;tw=(2*one,0)
    s,t=root(tw,q)
    C=root((tw[0]+s,t),q)
    c=root((tw[0]-s,t),q)
    eta=s-one,t
    f=[(one,0)]
    for i in range(3*n+1):
        k=C if i<2*n+1 else c
        f.append((0,0));f.append((0,0))
        for j in range(len(f)-1,0,-1):
            a,b=f[j];l,h=f[j-2] if j>=2 else (0,0)
            u,v=product(f[j-1],k,q)
            f[j]=(a+l+u,b+h+v)
    f.extend([(0,0),(0,0)])
    for j in range(len(f)-1,1,-1):f[j]=subtract(f[j],f[j-2])
    return f,C,eta
def matrix(n,f):
    def coeff(i):return f[i] if i>=0 else (0,0)
    for i in range(2,4*n,4):
        row=[]
        for j in range(n,-1,-1):
            a,b=coeff(i-j)
            if j!=n:
                c,d=coeff(i-2*n+j);a+=c;b+=d
            row.append((a if j else -a,b))
        yield row
def last_entry(A,q):
    n=len(A)
    for j in range(n-1):
        # Exclude the interval zero before each division.
        r=max(range(j,n),key=lambda i:abs(A[i][j][0])-A[i][j][1])
        A[j],A[r]=A[r],A[j]
        pivot=A[j]
        for i in range(j+1,n):
            row=A[i]
            if row[j]==(0,0):continue
            a,b=quotient(row[j],pivot[j],q)
            ap=abs(a)+b
            for k in range(j+1,n+1):
                c,d=pivot[k]
                if c==d==0:continue
                e,f=row[k]
                row[k]=e-((a*c)>>q),f+((ap*d+abs(c)*b)>>q)+2
    return quotient(A[-1][-1],A[-1][-2],q)
def calculate(n,q):
    f,C,eta=coeff(n,q)
    a,b=last_entry(list(matrix(n,f)),q)
    t,u=product((a,b),eta,q)
    m=n*C[0]+t;v=n*C[1]+u
    return F(m-v,2<<q),F(m+v,2<<q)
def fmt(x,up,places=22):
    a=x*10**places
    k=ceild(a.numerator,a.denominator) if up else a.numerator//a.denominator
    assert k>0
    return f'{k//10**places}.{k%10**places:0{places}d}'
def compute(n,q=0):
    for t in ([q] if q else [12*n+130,24*n+180,48*n+200]):
        try:
            a,b=calculate(n,t)
            print('height',n,'bits',t,'accuracy in bits',round(-math.log2(b-a),1),file=sys.stderr,flush=True)
            if 0<a<b and b-a<F(1,10**24):
                return n,t,fmt(a,False),fmt(b,True)
        except ArithmeticError:
            print('height',n,'bits',t,'unresolved pivot',file=sys.stderr,flush=True)
    raise ArithmeticError('increase precision')
def main():
    if not __debug__:raise RuntimeError('no optimization')
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['rows','bits','lo','hi'])
    nums=list(map(int,sys.argv[1:])) or [*range(1,18),32,64,128,256]
    for n in nums:
        out.writerow(compute(n))
        sys.stdout.flush()
if __name__=='__main__':main()
