if not __debug__:
    raise SystemExit("enable assertions")
"""Independent dyadic interval check, recomputing the original expectations."""
from collections import defaultdict
from bisect import bisect_right
from pathlib import Path
from math import comb
S=1<<61
P=175
T=1<<P

def div(a,b,upper):
    return -((-a)//b) if upper else a//b
def power(x,n,upper):
    # left to right binary exponentiation. Inputs are probabilities times S.
    v=T
    for k in range(n.bit_length()-1,-1,-1):
        v=div(v*v,T,upper)
        if (n>>k)&1:v=div(v*x,S,upper)
    return v

def counts(n,t,upper,derivative=False):
    return sum((1 if derivative else 3-k)*comb(n,k)*div(t**k*power(S-t,n-k,upper),S**k,upper) for k in range(3))

def verify(n):
    inputs,q,t,p,x=[list(map(int,s.split())) for s in Path(f'{n}.witness').read_text().splitlines()]
    row,lo,hi=map(int,Path(f'{n}.row').read_text().split())
    assert row==n==inputs[0] and lo==inputs[2] and len(q)==len(t)==len(p)==len(x)==3*(n-3)
    escape=inputs[1]*(T//S)
    body=sorted([(0,S-p[-1])]+[(v,a-b) for v,a,b in zip(x,p,[0]+p)])
    M=[0];H=[];Y=[0];L=escape*n*S; prev=0
    for u,mass in body:
        assert mass>=0
        if u!=prev:
            L+=(u-prev)*max(0,3*T-counts(n,S-M[-1],True))
            prev=u
        H.append(u*(T//S))
        M.append(M[-1]+mass)
        Y.append(Y[-1]+H[-1]*mass)
    assert M[-1]==S
    # Compute E[max(Vj,V(j-1)+X)] directly at upper continuation values.
    v=[0]*4
    for _ in range(n):
        out=[0]
        for j in range(1,4):
            i=bisect_right(H,v[j]-v[j-1])
            z=M[i]*v[j]+(S-M[i])*v[j-1]+Y[-1]-Y[i]
            out.append(escape+div(z,S,True))
        v=out
    gap=hi*L-S*S*v[-1]
    assert gap>=0
    # Chronological forward flow. Reproduce forced runs explicitly.
    w={3:T}
    terms=[]
    for remain in range(n,0,-1):
        next_w=defaultdict(int)
        for j,pj in w.items():
            if j==0:continue
            a=S if j>=remain else q[(j-1)*(n-3)+remain-j-1]
            if pj>0: terms.append((a,pj))
            if a: next_w[j-1]+=pj*a//S
            if a<S: next_w[j]+=pj*(S-a)//S
        w=next_w
    knots=sorted(q)+[S]
    terms.sort()
    slope=sum(v for _,v in terms)
    assert slope*S>=lo*T*n
    i=0; val=0; least=None
    for a,u,r in zip(t,knots,knots[1:]):
        while i<len(terms) and terms[i][0]<=u:
            b,w=terms[i];slope-=w;val+=w*b;i+=1
        B=3*T-counts(n,a,False)
        for end in (u,r):
            d=n*counts(n-1,a,end>=a,True)
            slack=(val+slope*end)*S-lo*(B*S+(end-a)*d)
            assert slack>=0,(n,u,end,a)
            if least is None or least>slack:least=slack
    print('n',n,'steps',3*n,'upper slack in ulps',gap/L,'endpoint tests',len(t)*2,'least tangent slack',least/(T*S*S),flush=True)
for n in [4,9,55,5200,9000]:
    verify(n)
