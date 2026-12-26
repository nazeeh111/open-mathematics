"""An independent upper recursion over integer pairs of budgets.

This implementation inverts the relation in w using exact powers.  It
stores the whole range needed by descendants of a reachable mass, and
tests quadratics in the monomial basis on rational panels.
"""
from pathlib import Path
from functools import lru_cache
import sys

S = 10**10
P = 10**12


def require(t):
    if not t:
        raise ArithmeticError("failed alternative comparison")


def bound(m, p, R):
    h = S//R
    require(h*R==S and 0<p<P and 2<=m<=36)
    # Common integer factors for z=f(w), both in units of 1/S.
    F = (m-1)**(m-1)
    G = m**m*S
    c0 = P-p
    f1 = F*c0**(m-1)
    size = (p*R+P-1)//P + 1
    require(size<=R)
    calls=0
    @lru_cache(None)
    def image(w):
        if not w:
            return 0
        # The float is a proposal only.
        g = int((m-1)*S*(w/(m*S))**(m/(m-1)))
        need = F*w**m
        while G*g**(m-1)<need:
            g+=1
        while g>0 and G*(g-1)**(m-1)>=need:
            g-=1
        require(G*g**(m-1)>=need and 0<=g<=w)
        return g
    @lru_cache(None)
    def span(y):
        # Largest point with f(w) <= y-1.
        lo=max(y-S,0)
        if y>S:
            end=G*(y-S)**(m-1)
            a,b=lo,y
            while b>a+1:
                w=(a+b)//2
                if F*w**m<=end:
                    a=w
                else:
                    b=w
            lo=a
            require(F*lo**m<=end)
        # Smallest point with p*w + (1-p)*(1+f(w)) >= y.
        def past(w):
            target=P*y-p*w-c0*S
            return target<=0 or f1*w**m>=G*target**(m-1)
        a,b=0,y
        while b>a+1:
            w=(a+b)//2
            if past(w):
                b=w
            else:
                a=w
        require(past(b) and lo<=b)
        return lo,b
    # D[j,b] is indexed starting at x=-1 for j=1 and at x=0 for j=2.
    D={}
    def get(j,b,y):
        if not j or y<=0:
            return 0
        require(y<=m*S)
        if not b:
            return y
        array=D[j,b]
        i,r=divmod(y-(b+j-2)*S,h)
        require(i>=0)
        if r==0:
            return array[i]
        return array[i]+((array[i+1]-array[i])*r+h-1)//h
    def upper(j,b,y):
        nonlocal calls
        if P*y<=c0*S:
            return 0
        start=get(j,b-1,y-S)
        if y==m*S:
            return max(start,get(j-1,b,y))
        w0,w1=span(y)
        def node(w):
            z=max(y-S,image(w))
            # a,d are the two unnormalized probabilities.
            a=S+z-y
            d=y-w
            require(0<=a and 0<=d and a+d>0)
            A=get(j-1,b,w)
            B=get(j,b-1,z)
            return (w,a,d,A,B,-(-(a*A+d*B)//(a+d)))
        i,k=node(w0),node(w1)
        v=max(i[5],k[5],start)
        stack=[(i,k)]
        while stack:
            calls+=1
            i,k=stack.pop()
            a,d,u,r=i[1:5]
            da,dd,du,dr=(k[e]-i[e] for e in range(1,5))
            target=v+5000
            # Upper quadratic f(x) = A*x^2 + B*x + C.
            A=da*du+dd*dr
            B=da*(u-target)+dd*(r-target)+a*du+d*dr
            C=a*(u-target)+d*(r-target)
            require(C<=0 and A+B+C<=0)
            # Only an interior maximum can exceed zero.
            if A>=0 or B<=0 or B>=-2*A or B*B<=4*A*C:
                continue
            w=(i[0]+k[0])//2
            require(i[0]<w<k[0])
            t=node(w)
            v=max(v,t[5])
            stack.extend(((t,k),(i,t)))
        return min(y,v+5000)
    for b in range(1,m+1):
        for j in (1,2):
            D[j,b]=[upper(j,b,b*S+h*x) for x in range((j-2)*R,(m-b)*size+1)]
    return D[2,m][0],calls


def run(file, first, last):
    tested=[]
    for row in Path(file).read_text().splitlines():
        m,_,_,p,c,_=map(int,row.split())
        if first<=m<=last:
            require(0<p<P and c>0)
            R=25 if m<=24 else 50 if m<=30 else 100 if m<=35 else 250
            u,t=bound(m,p,R)
            diff=c*S-P*u
            print(m,R,p,u,diff//S,t,flush=True)
            require(diff>0)
            if m<=31:
                require((400*diff)**2*(m+2)>2*m*(P*S)**2)
            tested.append(m)
    require(tested==list(range(first,last+1)))


if __name__=="__main__":
    run(sys.argv[1],*([2,36] if len(sys.argv)==2 else map(int,sys.argv[2:])))
