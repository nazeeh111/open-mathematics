"""Direct replay with a finite IID law and an explicit quantile policy.

The two displayed ratio bounds use only integer operations. Trial labels
and heights are input proposals. Both expectations for a proposed law
are recomputed. The policy bound holds even when observations have atoms.
"""
from collections import defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

D=10**16
Q=10**12


def need(t,why):
    if not t:
        raise ArithmeticError(why)


def records(line):
    n,h,d,*raw=map(int,line.split())
    f=list(zip(*[iter(raw)]*4))
    m=n-2
    need(4<=n<=255 and len(raw)==8*m and D<=h<=2*D,"trial format")
    need(sorted(i for i,_,_,_ in f)==list(range(1,2*m+1)),"labels")
    need(0<=f[0][1] and f[-1][1]<=D and
         all(a[1]<=b[1] for a,b in zip(f,f[1:])),"partition")
    return n,h,d,f


def policy(n,h,d,f):
    m=n-2
    unit=D**n
    def binomial(p,k,n):
        return sum(comb(n,i)*p**i*(D-p)**(n-i) for i in range(k))
    def pair(p):
        return n*D*binomial(p,2,n-1),2*binomial(p,3,n)
    mass={}
    action={}
    left,total=pair(0)
    for i,p,_,_ in f:
        right,u=pair(p)
        a,b=left-right,total-u
        need(0<=b<=a,"moments")
        mass[i]=a
        action[i]=-(-b*D//a) if a else 0
        left,total=right,u
    mass[0]=left
    need(sum(mass.values())==n*unit,"total measure")
    # Expected visits in units of D^(-n).
    visits=defaultdict(int)
    visits[2*m]=unit
    for j in (2,1):
        for b in range(m,0,-1):
            i=(j-1)*m+b
            need(visits[i]%D==0,"history weights")
            yes=(visits[i]//D)*action[i]
            no=visits[i]-yes
            need(0<=yes<=visits[i],"policy")
            if j>1:
                visits[i-m]+=yes
            if b>1:
                visits[i-1]+=no
            else:
                visits[0]+=j*no
    a=sum(max(0,D*mass[i]-h*visits[i]) for i in mass)
    return Fraction(2*D*unit-a,2*h*unit)

def propose(n,h,d,f):
    m=n-2
    heights={i:v for i,_,v,_ in f}
    slopes=[]
    base=d
    for i,p,v,_ in f:
        a=0 if i<=m else heights[i-m]
        b=d if i==1 else 2*d if i==m+1 else heights[i-1]
        base=min(base,v-b)
        slopes.append(max(0,b-a))
    # Enforce nonnegative rewards even for a poor proposal.
    slopes.sort(reverse=True)
    slopes.append(0)
    bumps=defaultdict(int)
    bumps[1]=max(0,base)*D
    for j,(_,p,_,_) in enumerate(f):
        if p:
            bumps[p]+=slopes[j]-slopes[j+1]
    return sorted((p,r) for p,r in bumps.items() if r>0)


def evaluate(n,layers):
    # A layer adds reward r on a uniform upper quantile of length p/D.
    total=sum(r for p,r in layers)
    atoms=[]
    old=0
    offline=0
    unit=D**n
    for p,r in layers:
        need(old<p<=D and r>0,"law")
        atoms.append((p-old,total))
        offline+=r*(2*unit-2*(D-p)**n-n*p*(D-p)**(n-1))
        total-=r
        old=p
    atoms.append((D-old,0))
    need(total==0 and sum(w for w,x in atoms)==D,"law mass")
    value=[0,0,0]
    scale=1
    for _ in range(n):
        value=[0]+[sum(w*max(value[k],scale*x+value[k-1]) for w,x in atoms)
                   for k in (1,2)]
        scale*=D
    need(0<value[2]<=offline,"expectations")
    return Fraction(value[2],offline)


def extract():
    out=[]
    for line in Path(__file__).with_name("arrays.txt").read_text().splitlines():
        row=records(line)
        n=row[0]
        L=policy(*row)
        if n<=39:
            layers=propose(*row)
            H=evaluate(n,layers)
            need(0<L<=H<=1,"two-sided enclosure")
            out.append((n,int(L*Q),-(-H*Q//1),len(layers)))
        else:
            need(0<L<=1,"policy guarantee")
            out.append((n,int(L*Q),Q,0))
    for n,l,u,count in out:
        m=n-2
        if m<=36:
            a,b=0,Q
            while b-a>1:
                z=(a+b)//2
                t=(Q-z)**(n-1)*(Q+(n-1)*z)
                if m*u*t>2*(Q-u)*Q**n:
                    a=z
                else:
                    b=z
            yield m,l,u,b,2*(Q-u),count
        else:
            yield m,l,u,0,2*(Q-l),count


if __name__=="__main__":
    for item in extract():
        print(*item)
