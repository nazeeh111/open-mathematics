"""Independent scalar interpolation for two-dimensional critical crossing masses.
No arch polynomial, moment, numerical differentiation or supplied table is used.
Compute in the ring R[z]/E(z), then solve an inhomogeneous linear system.
"""
from fractions import Fraction as F
import csv,sys,math

class Bounds:
    """Closed dyadic intervals, implemented independently with endpoint rounding."""
    def __init__(self,bits):
        self.q=bits;self.U=1<<bits
    def num(self,n):return n*self.U,n*self.U
    def add(self,x,y):return x[0]+y[0],x[1]+y[1]
    def sub(self,x,y):return x[0]-y[1],x[1]-y[0]
    def times(self,n,x):
        return (n*x[0],n*x[1]) if n>=0 else (n*x[1],n*x[0])
    def mul(self,x,y):
        a,b=x;c,d=y
        if a>=0:
            if c>=0:l,h=a*c,b*d
            elif d<=0:l,h=b*c,a*d
            else:l,h=b*c,b*d
        elif b<=0:
            if c>=0:l,h=a*d,b*c
            elif d<=0:l,h=b*d,a*c
            else:l,h=a*d,a*c
        elif c>=0:l,h=a*d,b*d
        elif d<=0:l,h=b*c,a*c
        else:l,h=min(a*d,b*c),max(a*c,b*d)
        return l>>self.q,-((-h)>>self.q)
    def sqrt(self,x):return math.isqrt(x[0]<<self.q),math.isqrt(x[1]<<self.q)+1
    def reciprocal(self,x):
        l,h=x
        if l<=0<=h:raise ArithmeticError('pivot includes zero')
        return (self.U**2)//h,-((-self.U**2)//l)
    def halves(self,x):return x[0]//2,-((-x[1])//2)
    def solve(self,A):
        # Eliminate in reverse column order, followed by forward substitution.
        m=len(A)
        for j in reversed(range(m)):
            r=max(range(j+1),key=lambda i:max(A[i][j][0],-A[i][j][1]))
            A[r],A[j]=A[j],A[r]
            y=A[j]
            u=self.reciprocal(y[j])
            for h in [*range(j),m]:y[h]=self.mul(y[h],u)
            for i in range(j):
                x=A[i];v=x[j]
                if v==(0,0):continue
                for h in range(j):x[h]=self.sub(x[h],self.mul(v,y[h]))
                x[m]=self.sub(x[m],self.mul(v,y[m]))
        sol=[]
        for row in A:
            t=row[-1]
            for j,x in enumerate(sol):t=self.sub(t,self.mul(x,row[j]))
            sol.append(t)
        return sol

def compute(n,offset,bits):
    assert n>=2 and n%2==0 and 0<=offset<=4
    R=Bounds(bits)
    add,sub,mul,k,root,half=R.add,R.sub,R.mul,R.times,R.sqrt,R.halves
    zero=R.num(0);one=R.num(1);two=R.num(2)
    d=half(root(two));C=half(root(add(two,root(two))));c2=half(sub(one,d))
    def conv(a,b):
        r=[zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x!=zero:
                for j,y in enumerate(b):
                    if y!=zero:r[i+j]=add(r[i+j],mul(x,y))
        return r
    # The two nodes m=e, lambda-e of a row have cos(2m) with
    # sum 2*C*cos(2e-lambda) and product cos(2e-lambda)^2 - c0^2.
    # Recover cos(2e-lambda) by bisecting 3(phi-pi/2) twice.
    P=[one]
    for j in range(n):
        t=(68+(-1)**j*offset)*(R.U//64)
        s=half(mul((t,t),root(R.num(3))))
        ca=sub(k(4,mul(s,mul(s,s))),k(3,s))
        b2=half(add(one,root(half(add(one,ca)))))
        P=conv(P,[sub(b2,c2),k(2,mul(C,root(b2))),one])
    m=2*n
    assert P[m]==one
    E=[k((-1)**j,x) for j,x in enumerate(P)]
    D=conv(P,[d,one])
    def reduce(a):
        a=list(a)
        for j in range(len(a)-1,m-1,-1):
            t=a[j]
            if t!=zero:
                for i in range(m):a[j-m+i]=sub(a[j-m+i],mul(t,E[i]))
        return a[:m]+[zero]*max(m-len(a),0)
    def plus(x,y):return [add(a,b) for a,b in zip(x,y,strict=True)]
    def minus(x,y):return [sub(a,b) for a,b in zip(x,y,strict=True)]
    def scale(x,t):return [mul(y,t) for y in x]
    def zmul(x):
        h=x[-1]
        return minus([zero]+x[:-1],scale(E[:-1],h)) if h!=zero else [zero]+x[:-1]
    def M(x,y):return reduce(conv(x,y))
    def S(x):return scale(zmul(x),k(2,d))
    def T(x):return minus(zmul(zmul(x)),scale(x,half(one)))
    # u,v are the shifts of z=cos(2s). The sum is 2*d*z and
    # their product is z*z-1/2. D(u)=H+K*u and D(v)=H+K*v.
    H=[zero]*m;K=[zero]*m
    for b in reversed(D):
        H,K=minus([b]+[zero]*(m-1),T(K)),plus(H,S(K))
    Cuv=plus(M(H,plus(H,S(K))),M(K,T(K)))
    h0=M(reduce(D),plus(plus(H,H),S(K)))
    h1=M(reduce(D),plus(S(H),T(plus(K,K))))
    A=[minus(h0,Cuv)];Cuv=zmul(Cuv)
    A.append(minus(h1,Cuv))
    for l in range(m+1):
        h0,h1=h1,minus(S(h1),T(h0))
        Cuv=zmul(Cuv)
        A.append(minus(h1,Cuv))
    # p(s)=(z^2-c0^2)*polynomial(z)/D(z). Its leading coefficient is four.
    cols=[minus(A[j+2],scale(A[j],c2)) for j in range(m+1)]
    cols[-1]=[k(-4,v) for v in cols[-1]]
    sol=R.solve([list(a) for a in zip(*cols,strict=True)])
    num=R.num(4);den=zero
    for u in sol:num=add(num,u)
    for u in D:den=add(den,u)
    y=half(mul(mul(num,sub(one,c2)),R.reciprocal(den)))
    return F(y[0],R.U),F(y[1],R.U)

def show(x,up):
    v=x*10**40
    a=-((-v.numerator)//v.denominator) if up else v.numerator//v.denominator
    assert 0<a<10**40
    return '0.'+str(a).zfill(40)
def main():
    if not __debug__:raise RuntimeError('assertions required')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows','j','bits','B_lo','B_hi'])
    ns=list(map(int,sys.argv[1:])) or [2,4,16,32,64]
    for n in ns:
        for j in (0,2,3,4):
            b=50*n+576
            l,h=compute(n,j,b)
            assert 0<l<=h<1 and h-l<F(1,10**42),(n,j,float(h-l))
            w.writerow([n,j,b,show(l,False),show(h,True)])
            sys.stdout.flush()
if __name__=='__main__':main()
