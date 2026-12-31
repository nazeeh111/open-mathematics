"""Physical D-count counterexample and exact boundary algebra. No external packages."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from collections import Counter

def actual(a,p,q):
    b=a+1
    P=a*b
    X=p*b+2;Y=q*a+2
    W=a*X+1;H=b*Y-1
    assert W*H%P==1
    xc=a*(X-1); yc=b*(Y-1)-1
    # The four grids are horizontal, vertical, vertical, horizontal respectively.
    grids=[(0,0,xc+1,yc,b,a),(xc+1,0,W,yc+1,a,b),
           (0,yc,xc,H,a,b),(xc,yc+1,W,H,b,a)]
    free=[(1<<W)-1]*H
    total=0
    for x,y,u,z,w,h in grids:
        assert 0<=x<u<=W and 0<=y<z<=H and (u-x)%w==(z-y)%h==0
        for i in range(x,u,w):
            mask=((1<<w)-1)<<i
            for j in range(y,z,h):
                total+=1
                for row in range(j,j+h):
                    assert free[row]&mask==mask
                    free[row]^=mask
    assert free[yc]==1<<xc and sum(r.bit_count() for r in free)==1
    assert total==W*H//P
    # Retained physical core cuts give the actual signs of its surviving boxes.
    xx=[x for x in range(0,xc+2,b) if x%a in (0,1)]
    yy=[y for y in range(0,yc+1,a) if (-y)%b in (0,1)]
    signs_x=[(r%a)-(l%a) for l,r in zip(xx,xx[1:])]
    signs_y=[((-r)%b)-((-l)%b) for l,r in zip(yy,yy[1:])]
    assert signs_x==[1,-1]*p+[1] and signs_y==[1,-1]*q+[1]
    counts=Counter(product(signs_x,signs_y))
    counts[1,1]+=1
    D=counts[-1,-1]
    assert D==p*q and sum(i*j*n for (i,j),n in counts.items())==2
    proposed=2/(2-F(1,a)-F(1,b))**2
    assert proposed<1
    print('actual',a,b,p,q,'walls',W,H,'tiles',total,'D',D,'proposed coefficient',proposed)

def algebra():
    cases=0
    for a,b in product(range(3,22),repeat=2):
        if gcd(a,b)!=1:continue
        U0=pow(b,-1,a)
        Z=(b*U0-1)//a
        h=min(U0,a-U0);l=min(Z,b-Z)
        U=F(b-l,l);V=F(a-h,h)
        A=(U+V)**2/2
        T=(U+1)*(V+1)
        g=U+V-(U-V)**2/2
        K=T/A
        assert K<=2/(2-F(l,b)-F(h,a))**2
        assert (V+1)/2<=U and (U+1)/2<=V
        assert max(T-U*U-3,0)+max(T-V*V-3,0)<=2*g
        for e,f in product((1,-1),repeat=2):
            d=(e<0)+(f<0)
            wx=2 if e<0 else V-1
            wy=2 if f<0 else U-1
            for p,q in [(1,1),(1,12),(23,4),(23,23),(0,2),(0,0),(40,500)]:
                P,Q=p+d,q+d
                pi=p+(e<0);chi=q+(f<0)
                for t in {1,min(a,b)-2}:
                    rho=F(t*l%b,b);z=F(t*h%a,a)
                    x=(U+1)*(P+f*rho); y=(V+1)*(Q+e*z)
                    if x<U+1 or y<V+1:continue
                    rhs=((x-wx)*(y-wy)+int(e<0)*chi*(V+1)**2/2+int(f<0)*pi*(U+1)**2/2
                         +e*Q*V*(V-1)+f*P*U*(U-1)+g*min(e*Q,f*P))
                    assert rhs<=T*(p+F(3,2))*(q+F(3,2)), (a,b,p,q,e,f,t)
                    cases+=1
    print('boundary arithmetic comparisons',cases)
if __name__=='__main__':
    for args in [(4,4,5),(5,9,9),(7,11,13),(9,22,22)]:actual(*args)
    algebra()
