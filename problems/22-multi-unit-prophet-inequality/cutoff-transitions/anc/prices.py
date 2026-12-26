"""Enclose the two-choice value directly from lines and a trial allocation."""
from fractions import Fraction as F
from pathlib import Path
from math import comb

D = 10**16
Q = 10**12


def need(t,msg):
    if not t:
        raise ArithmeticError(msg)


def pair(line):
    n,h,d,*row = map(int,line.split())
    M=n-2
    need(M>=1 and len(row)==8*M, "row length")
    items=[tuple(row[i:i+4]) for i in range(0,len(row),4)]
    v={i:x for i,p,x,e in items}
    need(set(v)==set(range(1,2*M+1)) and v[2*M]==D, "indices")
    # Integrated mass and first moment on [x,1] against n*Beta(2,M).
    def tail(x):
        t=1-x
        z=t**M
        return (n*z*((M+1)-M*t),
                z*((M+2)*(M+1)-2*M*(M+2)*t+M*(M+1)*t*t))

    lines=[]
    coeff=[0]*(2*M+1)
    def flow(x):
        t=D-x
        g=t**M
        return n*D*g*((M+1)*D-M*t),g*((M+2)*(M+1)*D*D-2*M*(M+2)*D*t+M*(M+1)*t*t)
    a,b=flow(0)
    left=0
    for i,p,x,e in items:
        need(left<=p<=D,"ordered cuts")
        c,z=flow(p)
        prob,sel=a-c,b-z
        a,b,left=c,z,p
        coeff[i]+=prob
        if i>M:
            coeff[i-M]-=sel
        k=1 if i<=M else 2
        j=i-1 if i not in (1,M+1) else 0
        coeff[j]-=(prob-sel)*(1 if j else k)
        A=0 if i<=M else v[i-M]
        B=v[j] if j else k*d
        lines.append((B-A,x-B))
    coeff[0]+=a
    # Root-normalized maximizer with every entry in [0,1].
    upper=F(coeff[-1]+sum(max(0,x) for x in coeff[:-1]),D**n)
    need(1 <= upper <= 2,"price")
    if M >= 37:
        return n,Q//upper,Q
    lines.append((0,d))
    hull=[]
    for slope,intercept in sorted(lines,key=lambda x:(-x[0],x[1])):
        if hull and hull[-1][0]==slope:
            continue
        while hull:
            u,v0,beg=hull[-1]
            meet=F(intercept-v0,u-slope)
            if meet>beg:
                break
            hull.pop()
        if not hull or meet<1:
            hull.append((slope,intercept,meet if hull else F(0)))
    need(hull and hull[0][2]==0,"left endpoint")
    lower=0
    a,b=tail(F(0))
    for i,(u,v0,beg) in enumerate(hull):
        end=hull[i+1][2] if i+1<len(hull) else F(1)
        need(beg<end and all(u*x+v0<=s*x+y for x in (beg,end)
                           for s,y in lines),"lower envelope")
        c,z=tail(end)
        lower+=v0*(a-c)+u*(b-z)
        a,b=c,z
    lower/=D
    need(1<=lower<=upper,"reciprocal bounds")
    return n,Q//upper,-(-Q//lower)


def values(file):
    for row in Path(file).read_text().splitlines():
        yield pair(row)

def sep(m, v):
    # Cutoff for the proposed lower or upper bound v / Q.
    l,h=0,Q
    while h-l>1:
        p=(l+h)//2
        if m*v*(Q-p)**(m+1)*(Q+(m+1)*p)>2*(Q-v)*Q**(m+2):
            l=p
        else:
            h=p
    return l,h


def plan():
    prices = {}
    for n,l,u in values(Path(__file__).with_name("arrays.txt")):
        m=n-2
        need(m not in prices and 0<l<=u<=Q,"two-choice inputs")
        prices[m]=(l,u)
    need(sorted(prices)==list(range(2,87))+[100,133,180,253],"prices")
    for m,(l,u) in prices.items():
        if m<=36:
            R=40 if m<31 else 80 if m<34 else 160 if m<36 else 400
            yield m,l,u,sep(m,u)[1],2*(Q-u),R
        else:
            yield m,l,u,sep(m,l)[0],2*(Q-l),0


if __name__=="__main__":
    for row in plan():
        print(*row)
