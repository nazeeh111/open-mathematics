"""One growing linear system for the critical crossing masses at every height.
Uses (5.1)-(5.2) from the prescribed boundary endpoints preprint with D=2 C_lambda-1.
All enclosures use integers at binary scale 2^bits. No input data or third-party modules.
"""
from math import comb,factorial
from fractions import Fraction as F
from arch_poly import root,product,quotient,subtract,fmt
import sys,csv

def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],a[1]
def mul(n,a):return n*a[0],abs(n)*a[1]
def div(a,n):
    x,r=a
    k=x//n
    return k,(x-k*n+r+n-1)//n
Z=(0,0)
def projection(N,q):
    U=1<<q
    I=(U,0);t=root((2*U,0),q);eta=subtract(t,I)
    C=div(root(add(mul(2,I),t),q),2)
    c=div(root(subtract(mul(2,I),t),q),2)
    def cos(j):
        j=j%16
        if j>8:j=16-j
        if j>4:return neg(cos(8-j))
        return [I,C,div(t,2),c,Z][j]
    M=4*N+4
    tables=[]
    for j in range(8):
        v=[quotient(cos(4-j),add(I,cos(j)),q) if j else Z]
        # Taylor coefficients of tan about j*pi/16 by T'=1+T^2.
        for r in range(M):
            a=I if r==0 else Z
            for i in range((r+1)//2):
                if v[i]!=Z and v[r-i]!=Z:
                    p=product(v[i],v[r-i],q)
                    a=add(a,mul(2,p))
            if r%2==0 and v[r//2]!=Z:
                a=add(a,product(v[r//2],v[r//2],q))
            v.append(div(a,r+1))
        tables.append(v)
    def T(j,k):
        p=tables[abs(j)][k]
        return neg(p) if j<0 and not k%2 else p
    def W(j,k):return mul(k+1,T(j,k+1))
    def E(j,k):return div(subtract(T(j+2,k),T(j-2,k)),2)
    def D(fn,j,k):
        return subtract(add(fn(j+2,k),fn(j-2,k)),fn(j,k))
    # Test 0 is point evaluation at zero, test g is the integral of C_t.
    # Columns f carry the factor D in the weight, column R=c3-h1
    # carries C_{5lambda/2}-C_{3lambda/2}, column H=h0 carries 1.
    def instrument(tag,v,j):
        if tag=='zero':return I if not j else Z
        if tag=='minus4':return div(mul(1<<j,cos(v+4*j)),factorial(j))
        raise ValueError(tag)
    def entry(test,column):
        if test in ('zero','minus4'):
            if column=='H':return I if test=='zero' else quotient(I,eta,q)
            if column=='R':return Z if test=='zero' else subtract(c,quotient(C,eta,q))
            return instrument(test,*column)
        def pair(v,j,weighted):
            if test=='g':return D(E,v,j) if weighted else E(v,j)
            u,i=test;r=i+j
            def f(x):return D(W,x,r) if weighted else W(x,r)
            return div(mul(comb(r,i),add(f(u+v),mul((-1)**j,f(u-v)))),2)
        if column=='H':return pair(0,0,False)
        if column=='R':return subtract(pair(5,0,False),pair(3,0,False))
        return pair(*column,True)
    growing=[tag for i in range(N) for tag in ((0,2*i),(2,i))]
    cols=[(1,0),'R',*growing,'H']
    rows=['zero','g',*growing,'minus4']
    A=[[entry(i,j) for j in cols] for i in rows]
    return A,mul(2,eta)

def sweep(N,q):
    A,prefactor=projection(N,q)
    n=len(A)
    for j in range(n-1):
        # Pivot only within the next two equations so all earlier answers
        # are the leading Schur complements of exactly the intended systems.
        if j%2==0:
            r=max([j,j+1],key=lambda i:abs(A[i][j][0])-A[i][j][1])
            A[j],A[r]=A[r],A[j]
        P=A[j]
        if abs(P[j][0])<=P[j][1]:raise ArithmeticError('unresolved pivot '+str(j))
        for i in range(j+1,n):
            V=A[i]
            if V[j]==Z:continue
            a,b=quotient(V[j],P[j],q);u=abs(a)+b
            for k in range(j+1,n):
                c,d=P[k]
                if c==d==0:continue
                e,f=V[k]
                V[k]=e-((a*c)>>q),f+((abs(c)*b+u*d)>>q)+2
        if j%2==1 and j>1:
            center,rad=product(prefactor,A[-1][-1],q)
            lo=F(center-rad,1<<q);hi=F(center+rad,1<<q)
            digits=q-(2*rad).bit_length()
            yield j//2,lo,hi,digits
def main():
    if not __debug__:raise RuntimeError('need assertions')
    n=int(sys.argv[1]) if len(sys.argv)>=2 else 128
    b=int(sys.argv[2]) if len(sys.argv)>=3 else 28*n+384
    assert n>0 and b>=128
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['height','B_lo','B_hi'])
    prev=F(1)
    for h,a,z,k in sweep(n,b):
        if h<=4 or h%8==0 or h==n:
            print('N',h,'precision',b,'accuracy bits at least',k,file=sys.stderr,flush=True)
        if not 0<a<z<prev or k<82:raise ArithmeticError('increase precision at '+str(h))
        prev=a
        out.writerow([h,fmt(a,False,22),fmt(z,True,22)])
        sys.stdout.flush()
if __name__=='__main__':main()
