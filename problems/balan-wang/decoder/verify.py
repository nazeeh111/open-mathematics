"""Independent integer and rational checker for bw-recovery-v1.

No imports from the solver, design programs or numerical libraries.
The complete sign enumeration is in ordinary binary order.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb,lcm
from pathlib import Path
import json
import sys


def check(test,name):
    if not test:
        raise ValueError(name)


def scalar(x):
    check(type(x) in (int,str),'rational encoding')
    return F(x)


def vector(x,n):
    check(type(x) is list and len(x)==n,'vector length')
    return list(map(scalar,x))


def dot(x,z):
    return sum(a*b for a,b in zip(x,z,strict=True))


def check_frame(rows,a):
    """Every shifted row Gramian is PSD, including equality at the last pivot."""
    n=len(rows); m=len(rows[0])
    p=a.numerator; q=a.denominator
    mat=[[dot(x,z)*(q-int(i==j)*p) for j,z in enumerate(rows)]
         for i,x in enumerate(rows)]

    def dfs(h,first,need,last):
        if need==1:
            check(all(h[i][i]>=0 for i in range(first,n)),'false frame bound')
            return n-first
        total=0
        for i in range(first,n-need+1):
            pivot=h[i][i]
            check(pivot>0,'nonpositive proper prefix')
            child=[[] for _ in range(n)]
            for j in range(i+1,n):
                line=[0]*(i+1)
                for k in range(i+1,j+1):
                    v,r=divmod(h[j][k]*pivot-h[j][i]*h[k][i],last)
                    check(r==0,'inexact division')
                    line.append(v)
                child[j]=line
            total+=dfs(child,i+1,need-1,pivot)
        return total

    mass=dfs(mat,0,m,1)
    check(mass==comb(n,m),'row set coverage')
    return mass


def ldl(g,r):
    """Factor g-rI as L D L' and return a linear solver."""
    m=len(g)
    l=[[F(0)]*m for _ in g]
    d=[]
    for i in range(m):
        l[i][i]=F(1)
        for j in range(i):
            l[i][j]=(g[i][j]-sum(l[i][k]*l[j][k]*d[k] for k in range(j)))/d[j]
        d.append(g[i][i]-r-sum(l[i][j]**2*d[j] for j in range(i)))
        check(d[-1]>0,'Gram shift')
    def solve(z):
        u=list(z)
        for i in range(m):
            u[i]-=sum(l[i][j]*u[j] for j in range(i))
        for i in reversed(range(m)):
            u[i]=u[i]/d[i]-sum(l[j][i]*u[j] for j in range(i+1,m))
        return u
    return solve


def integer_test(parts,solve,y2):
    """Independent score: all-positive value minus four times the cut weight."""
    n=len(parts)
    all_pos=list(map(sum,zip(*parts,strict=True)))
    initial=dot(all_pos,solve(all_pos))-y2
    cross=[]
    for i,v in enumerate(parts):
        r=solve(v)
        for j in range(i):
            cross.append((i,j,4*dot(r,parts[j])))
    den=lcm(initial.denominator,*(w.denominator for i,j,w in cross))
    costs=[(i,j,int(w*den)) for i,j,w in cross if w]
    high=int(initial*den)
    def evaluate(mask):
        return high-sum(w for i,j,w in costs if (mask>>i ^ mask>>j)&1)
    return evaluate


def verify(cert):
    check(cert['format']=='bw-recovery-v1','result format')
    data=cert['observation']
    check(data['format']=='bw-observation-v1','observation format')
    x=data['rows']
    n=len(x); m=(n+1)//2
    check(type(x) is list and 2<=m and n==2*m-1,'dimension')
    check(all(type(row) is list and len(row)==m and all(type(v) is int for v in row)
              and any(row) for row in x),'frame entries')
    a=scalar(data['lower_squared'])
    check(0<a<=1,'squared lower bound')
    mass=check_frame(x,a)
    b=[max(F(0),z) for z in vector(data['data'],n)]
    w=[F(1,dot(r,r)) for r in x]
    y2=sum(k*z*z for k,z in zip(w,b,strict=True))
    parts=[[k*z*t for t in r] for k,z,r in zip(w,b,x,strict=True)]
    g=[[sum(x[i][j]*x[i][k]*w[i] for i in range(n))
        for j in range(m)] for k in range(m)]
    solve0=ldl(g,F(0))
    fixed=ldl(g,a)
    cutoff=ldl(g,(F(2,5) if m%2 else F(1,3))*a)
    adm=integer_test(parts,cutoff,y2)
    ls=integer_test(parts,solve0,y2)
    end=1<<(n-1)
    best=cert['ls_mask']
    check(type(best) is int and 0<=best<end,'LS orientation')
    current=ls(best)
    keep=[]
    for j in range(end):
        check(ls(j)<=current,'better LS signs')
        if adm(j)>0:
            keep.append(j)
    def rhs(mask):
        return [sum((-v if (mask>>i)&1 else v) for i,v in enumerate(col))
                for col in zip(*parts,strict=True)]
    fit=vector(cert['least_squares'],m)
    check(fit==solve0(rhs(best)),'LS candidate')
    cost=sum(w[i]*(abs(dot(x[i],fit))-b[i])**2 for i in range(n))
    check(cost==y2-dot(fit,rhs(best)),'LS residual')
    anchor=cert['anchor']
    z=vector(cert['estimate'],m)
    check(type(cert['retained']) is int and cert['retained']==len(keep),'list count')
    if not keep:
        check(anchor is None and cert['bound'] is None and cert['weights']==[]
              and not any(z),'empty list')
    else:
        check(type(anchor) is int and anchor in keep,'anchor not retained')
        t=scalar(cert['bound'])
        check(t<=0,'positive maximum')
        active={}
        for j in keep:
            if (anchor^j).bit_count()>=m:
                j^=(1<<n)-1
            u=fixed([v-a*s for v,s in zip(rhs(j),z,strict=True)])
            e2=sum(w[i]*(dot(x[i],u)-(-b[i] if j>>i&1 else b[i]))**2 for i in range(n))
            excess=a*sum((v-s)**2 for v,s in zip(u,z,strict=True))-e2
            check(excess<=t,'quadratic inequality')
            if excess==t:
                active[j]=u
        weights=cert['weights']
        check(type(weights) is list and 1<=len(weights)<=m+1,'weight support')
        jset=set()
        total=F(0)
        bary=[F(0)]*m
        for j,c in weights:
            check(type(j) is int and j in active and j not in jset,'inactive or repeated weight')
            jset.add(j)
            p=scalar(c)
            check(p>0,'nonpositive weight')
            total+=p
            for i in range(m):
                bary[i]+=p*active[j][i]
        check(total==1 and bary==z,'center condition')
    return f'm={m} {mass} bases, {end} signs, {len(keep)} retained, {len(cert["weights"])} active weights'


if __name__=='__main__':
    if len(sys.argv)<2:
        raise SystemExit('usage: python verify.py certificate.json ...')
    for name in sys.argv[1:]:
        print(name,verify(json.loads(Path(name).read_text())),flush=True)
