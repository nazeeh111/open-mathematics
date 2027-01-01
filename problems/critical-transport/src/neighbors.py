"""Two distinct boundary derivatives of the strip polynomial.
All internal balls are in units of 2^(-bits). No spin or walk inputs.
"""
import csv,sys
from fractions import Fraction as F
from arch_poly import coeff,root,matrix,product,quotient,subtract,ceild
from angle_mass import k,add,Z,half

def fmt(x,hi,p=22):
    y=x*10**p
    n=ceild(y.numerator,y.denominator) if hi else y.numerator//y.denominator
    return ('-' if n<0 else '')+f'{abs(n)//10**p}.{abs(n)%10**p:0{p}d}'

def derivative(P,R,T,q):
    # P(a) x(a) = b(a) and differentiated equations. R is the
    # derivative and T the second derivative, ordinary or mixed.
    n=len(P)
    b=[row[-1] for row in P]
    ops=[]
    for j in range(n):
        r=max(range(j,n),key=lambda i:abs(P[i][j][0])-P[i][j][1])
        P[j],P[r]=P[r],P[j];row=P[j];factors=[]
        if abs(row[j][0])<=row[j][1]:raise ArithmeticError('unresolved pivot '+str(j))
        for i in range(j+1,n):
            a=P[i]
            if a[j]==Z:continue
            u=quotient(a[j],row[j],q)
            factors.append((i,u))
            for l in range(j+1,n):
                if row[l]!=Z:a[l]=subtract(a[l],product(u,row[l],q))
        ops.append((r,factors))
    def solve(b):
        for j,(r,factors) in enumerate(ops):
            b[j],b[r]=b[r],b[j]
            for i,u in factors:b[i]=subtract(b[i],product(u,b[j],q))
        for i in reversed(range(n)):
            for j in range(i+1,n):b[i]=subtract(b[i],product(P[i][j],b[j],q))
            b[i]=quotient(b[i],P[i][i],q)
        return b
    def residual(M,x,c=True):
        b=[row[-1] if c else Z for row in M]
        for i,row in enumerate(M):
            for j,u in enumerate(row[:-1]):
                if u!=Z:b[i]=subtract(b[i],product(u,x[j],q))
        return b
    x=solve(b)
    v=solve(residual(R,x))
    a=solve([add(t,k(2,u)) for t,u in zip(residual(T,x),residual(R,v,False),strict=True)])
    return v[-1],a[-1]

def measure(n,q):
    base,c2,eta=coeff(n,q)
    scale=1<<q;I=(scale,0);C=half(c2)
    d=half(add(eta,I));c=half(root(subtract(k(2,I),k(2,d)),q))
    def mul(a,b):return product(a,b,q) if a!=Z and b!=Z else Z
    def conv(a,b):
        L=[Z]*(len(a)+len(b)-1)
        for i,y in enumerate(b):
            if y!=Z:
                for j,x in enumerate(a):L[i+j]=add(L[i+j],mul(x,y))
        return L
    def join(*lst):
        return [tuple(map(sum,zip(*a))) for a in zip(*lst,strict=True)]
    # a(v)=cos(2v-3 lambda) at zero. Primes differentiate v.
    cp=c2;cpp=k(-4,c)
    def quad(x):return [Z,k(2,x),Z]
    def quartic(x,y):
        z=k(4,mul(d,x));return [Z,z,k(8,y),z,Z]
    a=[I,k(2,c),I];b=[I,k(4,mul(d,c)),k(4,mul(c,c)),k(4,mul(d,c)),I]
    ap=quad(cp);app=quad(cpp)
    bp=quartic(cp,mul(c,cp));bpp=quartic(cpp,add(mul(cp,cp),mul(c,cpp)))
    D=conv(a,b)
    R=join(conv(a,bp),conv(ap,b))
    T=join(conv(a,bpp),conv(app,b),conv(ap,bp),conv(ap,bp))
    def system(f,g,h,t):
        return derivative(*[list(matrix(n+t,conv(base,v))) for v in (f,g,h)],q)
    dv,dvv=system(D,R,T,1)
    du,duv=system(conv(D,D),conv(D,R),conv(R,R),2)
    def coeff_m(z):return half(mul(eta,z))
    m1=add(cp,coeff_m(dv));m2=add(cpp,coeff_m(dvv))
    m3=add(cp,coeff_m(du));m4=coeff_m(duv)
    def interval(x):
        u,r=x
        return F(u-r,scale),F(u+r,scale)
    assert abs(m1[0]-m3[0])<=m1[1]+m3[1]
    B=mul(C,m1);r=mul(d,eta)
    p=add(r,half(mul(d,quotient(m2,m1,q))))
    # A single horizontal return in the flat row contributes 2*c*z,
    # and the bottom flux costs another factor 2*c.
    l=k(-1,mul(d,quotient(m4,mul(k(4,mul(c,c)),m3),q)))
    A=half(quotient(mul(B,p),c,q));L=mul(B,l)
    err=subtract(p,mul(r,subtract(I,l)))
    return [interval(v) for v in (B,A,L,p,l,err,k(n,l),k(n,subtract(r,p)))]

names=('B','A','L','prob','two_over_one','defect','scaled_two','scaled_gap')
def main():
    if not __debug__:raise RuntimeError('assertions required')
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['rows','bits',*[k+'_'+t for k in names for t in ('lo','hi')]])
    for n in list(map(int,sys.argv[1:])) or [*range(1,9),16,32,64]:
        q=35*n+512
        a=measure(n,q)
        assert all(0<=b-c<F(1,10**24) for c,b in a)
        w.writerow([n,q,*[fmt(t,j) for x in a for j,t in enumerate(x)]])
        sys.stdout.flush()
if __name__=='__main__':main()
