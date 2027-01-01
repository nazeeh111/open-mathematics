"""Exact outward integer enclosures for two observables of a rhombic SAW.
One is the arch moment. The other uses the derivative at an extra flat row.
The interval operations use integer pairs (center, radius) in units 2^-q.
"""
import sys,csv
from fractions import Fraction as F
from arch_poly import root,product,quotient,subtract,matrix,last_entry,fmt

Z=(0,0)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def k(n,x):return n*x[0],abs(n)*x[1]
def half(x):return x[0]//2,(x[1]+1+x[0]%2)//2
def solve_pair(A,T,q):
    # A and T are the augmented system and its derivative. Store the
    # elementary operations and reuse them to solve for the derivative.
    n=len(A);ops=[]
    def back(b):
        x=[Z]*n
        for i in reversed(range(n)):
            v=b[i]
            for j in range(i+1,n):
                v=subtract(v,product(A[i][j],x[j],q))
            x[i]=quotient(v,A[i][i],q)
        return x
    for j in range(n):
        r=max(range(j,n),key=lambda i:abs(A[i][j][0])-A[i][j][1])
        if abs(A[r][j][0])<=A[r][j][1]:raise ArithmeticError('unresolved derivative pivot '+str(j))
        A[j],A[r]=A[r],A[j];P=A[j];factors=[]
        for i in range(j+1,n):
            row=A[i]
            if row[j]==Z:continue
            a=quotient(row[j],P[j],q)
            factors.append((i,a))
            for l in range(j+1,n+1):
                if P[l]!=Z:row[l]=subtract(row[l],product(a,P[l],q))
        ops.append((r,factors))
    x=back([z[-1] for z in A]);rhs=[]
    for R in T:
        v=R[-1]
        for j,f in enumerate(R[:-1]):
            if f!=Z:v=subtract(v,product(f,x[j],q))
        rhs.append(v)
    for j,(r,factors) in enumerate(ops):
        rhs[j],rhs[r]=rhs[r],rhs[j]
        for i,m in factors:rhs[i]=subtract(rhs[i],product(m,rhs[j],q))
    return x[-1],back(rhs)[-1]
def calculate(angles,q,*,heights64=False):
    U=1<<q
    I=(U,0)
    t=root(k(2,I),q)
    d=half(t);C=half(root(add(k(2,I),t),q));c=half(root(subtract(k(2,I),t),q))
    eta=subtract(t,I)
    C1=half(root(add(k(2,I),k(2,C)),q))
    cosines={60:C,120:C,75:C1,105:C1,90:I}
    def mul(x,y):return product(x,y,q) if x!=Z and y!=Z else Z
    def convolve(F,G):
        ans=[Z]*(len(F)+len(G)-1)
        for j,b in enumerate(G):
            for i,a in enumerate(F):
                if not a==b==Z:ans[i+j]=add(ans[i+j],mul(a,b))
        return ans
    def parameter(a):
        r=k(4,mul(d,a))
        return [I,k(2,a),I],[I,r,k(4,mul(a,a)),r,I]
    n=len(angles)
    poly=convolve([I,Z,k(-1,I)],[I,k(2,C),I]);total=Z
    for v in angles:
        if heights64:
            if not (isinstance(v,int) and 64<=v<=73 and q>=6):raise ValueError(v)
            # t=v/64 and nu=sin(3 phi)=3 sqrt(3) (t-t^3)/2.
            h=(v*(U//64),0)
            nu=half(k(3,mul(root(k(3,I),q),subtract(h,mul(h,mul(h,h))))))
            a=root(half(add(I,root(half(subtract(I,nu)),q))),q)
        else:a=cosines[v]
        b,g=parameter(a)
        poly=convolve(poly,convolve(b,g));total=add(total,a)
    def convert(x):return F(x[0]-x[1],U),F(x[0]+x[1],U)
    def moment(first):return add(total,half(mul(eta,first)))
    m=convert(moment(last_entry(list(matrix(n,poly)),q)))
    # Append the factor at a=cos(3*pi/8), differentiating with respect to a.
    b,g=parameter(c)
    flat=convolve(poly,convolve(b,g))
    d1=convolve([Z,k(2,I),Z],g)
    d2=convolve(b,[Z,k(4,d),k(8,c),k(4,d),Z])
    deriv=convolve(poly,[add(a,b) for a,b in zip(d1,d2)])
    a,u=solve_pair(list(matrix(n+1,flat)),list(matrix(n+1,deriv)),q)
    flat_raw=convert(add(moment(a),c))
    assert max(m[0],flat_raw[0])<=min(m[1],flat_raw[1])
    # a'(0)=2sin(3*pi/8).  The imaginary flux factor is sin(v)/sin(3*pi/8).
    B=convert(mul(k(2,mul(C,C)),add(I,half(mul(eta,u)))))
    return m,B
def schedule(n):
    yield 'regular',[60]*n
    yield 'square',[90]*n
    mixed=[60,75,90,105]
    yield 'mixed',[mixed[j%4] for j in range(n)]
def main():
    if not __debug__:raise RuntimeError('need assertions')
    sizes=[int(n) for n in sys.argv[1:]] or [1,2,3,4,6,8,12,16,32,64]
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['case','rows','bits','m_lo','m_hi','B_lo','B_hi'])
    for n in sizes:
        for name,angles in schedule(n):
            if name=='regular' and n>16:continue
            if name=='mixed' and n%4:continue
            q=20*n+224
            m,B=calculate(angles,q)
            assert 0<B[0]<B[1]<1 and 0<m[0]<m[1]
            assert max(B[1]-B[0],m[1]-m[0])<F(1,10**24)
            print('resolved',name,n,'at',q,file=sys.stderr,flush=True)
            w.writerow([name,n,q]+[fmt(value,hi,22) for pair in [m,B] for hi,value in enumerate(pair)])
            sys.stdout.flush()
if __name__=='__main__':main()
