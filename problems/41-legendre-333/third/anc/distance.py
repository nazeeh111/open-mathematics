"""Remaining tests for separation of the trivial equivalence orbit."""
from itertools import combinations,product
from math import gcd
import lift
from defects import H,L,E,G,GG,diff,eye
from collections import Counter
if not __debug__:raise RuntimeError('Enable assertions.')

def projected(P):
    A,B=P
    def distance(x,y,u,h):
        return sum(abs(z-y[(i*u+h)%111]) for i,z in enumerate(x))//2
    def least(x,y,u):
        return min(distance(x,y,u,h)for h in range(111))
    other=1000
    cross=1000
    for u in range(1,111):
        if gcd(111,u)>1:continue
        cross=min(cross,least(A,B,u))
        # Either row can reverse independently.
        if u not in (1,10,100,110,101,11):
            for e in (-1,1):other=min(other,least(A,A,u)+least(B,B,e*u))
    def noncentral(x):return min(distance(x,x,1,h)for h in range(1,111))
    def shifted(x,y):
        # At an ordinary nonzero shift use the other word as well.
        return min(max(distance(x,x,1,h),1+distance(y,[-v for v in y],1,h))
                   for h in range(1,111))
    def counts(x):return [sum(abs(q)==1 for q in x[t::3])for t in range(3)]
    a,b=counts(A),counts(B)
    return ([other,cross,noncentral(A),noncentral(B),least(A,A,-1),least(B,B,-1),
             shifted(A,B),shifted(B,A)],a,b)

def inverse_columns(A,n):
    # A has full column rank. Retain all redundant equations.
    M=[r+eye(len(A),i) for i,r in enumerate(A)]
    for j in range(n):
        k=next(k for k in range(j,len(M))if M[k][j])
        x=[u*M[k][j]%3 for u in M[k]]
        M[k],M[j]=M[j],x
        for i,r in enumerate(M):
            if i!=j:M[i]=[(y-r[j]*v)%3 for y,v in zip(r,x)]
    return [v[n:] for v in M]

def partner(pair):
    P=lift.Problem(pair)
    A,B=pair
    m,n=P.m,P.n
    # Recreate the ordered lists in lift.py. First choose a depth,
    # then the next increment and the sum of the three depths.
    groups=[]
    for u,x in enumerate(pair):
        J={j for j,v in enumerate(x)if j%37 and abs(v)==1}
        while J:
            q=lift.orbit(max(J))
            J.difference_update(q)
            if not u:J.difference_update(111-i for i in q)
            def make(i,k):return lift.put(x,i,k)+(0 if u else lift.put(x,111-i,(-k)%3))
            v=[sum(make(i,(c+h*p+s*(h==2))%3)for h,i in enumerate(q))
               for s,p,c in product(range(3),repeat=3)]
            groups.append((u,q[0]%3,v))
    assert len(groups)==m
    def signs(s,p,c,t=1):
        v=P.fixed[:];v[0]|=P.center[t%3]|P.other[c[-1]]
        for i,(u,_,r)in enumerate(groups):v[u]|=r[9*s[i]+3*p[i]+c[i]]
        return v
    def rhs(s,p):
        v=signs(s,p,[0]*(m+1))
        e,f,g=L(v,H),L(v,G),L(v,GG)
        return [(i+j+k)%3 for i,j,k in zip(e,f,g)],diff(f,e)
    z=[0]*m
    first=[]
    for j in range(n):
        a,b=rhs(eye(m,j),z)
        c,d=rhs(z,eye(m,j))
        assert a==d and not any(c)
        first.append(a)
    Q=inverse_columns([list(x)for x in zip(*first)],n)
    def fill(x,b):
        y=[-sum(u*v for u,v in zip(row,b))%3 for row in Q]
        if any(y[n:]):return False
        x[:n]=y[:n]
        return True
    num=Counter()
    for rho,beta in product(range(3),repeat=2):
        central=int(bool((rho+beta)%3))+int(bool((beta-rho)%3))
        for w in (1,2):
            if central+2*w>4:continue
            # At least one irregular B orbit is required. No other
            # B orbit can change if there are at most eight differences.
            for q in combinations(range(n,m),w):
                for values in product((1,2),repeat=w):
                    s=z[:]
                    for i,v in zip(q,values):s[i]=v
                    a,_=rhs(s,z)
                    num['input']+=3**w
                    if not fill(s,a):continue
                    num['sum']+=3**w
                    for slopes in product(range(3),repeat=w):
                        p=z[:]
                        for i in range(n,m):p[i]=(rho*groups[i][1]+beta)%3
                        for i,v in zip(q,slopes):p[i]=v
                        a,b=rhs(s,p)
                        assert not any(a)
                        if not fill(p,b):continue
                        num['increment']+=1
                        for t in (-1,1):
                            def constraints(c):
                                v=signs(s,p,c,t)
                                return L(v,H)+diff(E(v,H),E(v,G))+diff(E(v,H),E(v,GG))
                            assert lift.linear(constraints,m+1) is None
    return [num[k]for k in ('input','sum','increment')]

def check():
    stats=[[130,80,74,112,80,100,110,112],[114,82,90,94,84,90,100,98]]
    rows=[([31,31,31],[24,31,19]),([25,31,31],[30,22,28])]
    for i,pair in enumerate(lift.words()):
        s,x,y=projected(pair)
        print('Projection',i,s,x,y,flush=True)
        assert s==stats[i]and (x,y)==rows[i]
        assert min(sum(x)-max(x),sum(y)-max(y))>=42
        assert min(sum(x),sum(y))>=42
        q=partner(pair)
        print('Partner',i,q,flush=True)
        assert q==[[11232,324,12],[13104,144,0]][i]
    assert len([u for u in range(333)if gcd(u,333)==1])*4*333**2==95808096
if __name__=='__main__':check()
