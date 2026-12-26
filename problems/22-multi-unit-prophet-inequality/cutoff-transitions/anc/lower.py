"""Lower certificates with a bounded set of actions and free selection budget."""
from functools import lru_cache
from pathlib import Path
from math import comb, isqrt
from runpy import run_path
import sys

here=Path(__file__).parent
basic=run_path(str(here/"upper.py"))
extra=run_path(str(here/"two.py"))
S,P,limit,need=(basic[x] for x in ("S","P","limit","require"))


def corner(k,m):
    h=limit(k,m)
    d=isqrt(k*m*S**2//(k+m))//400
    a=k*m*(k+m)
    u=15015*a-1500*m*m-10000*k*m-10300*k*k
    v=100000*a*(h+1)-11750*k*m*m*S
    need(v>0 and v*v*(k+m)>(u*S)**2*k*m,"strict upper allowance")
    need((400*(d+1))**2*(k+m)>k*m*S**2,"scale")
    return h+1,h+d+2


def cutoff(k,m,c,p):
    t=sum(comb(k+m,i)*p**i*(P-p)**(k+m-i) for i in range(k))
    return (k*S-c)*m*t>k*c*P**(k+m)


def vertices(m,p,L,R):
    """Build lines, with all real comparisons replaced by integer inequalities.

    The mesh R and the inversion at precision V merely choose the tangents.
    Each accepted line is valid over the full state interval.
    """
    T,V=10**6,10**8
    eta=P-p
    need(1<=L<=m and 0<p<P and R>0,"group")
    power=V**m
    small=T**m
    @lru_cache(None)
    def look(i):
        a,b=0,V
        goal=P*i*power
        while b-a>1:
            t=(a+b)//2
            if R*(p*m*V*t**(m-1)+eta*(power+(m-1)*t**m))<=goal:
                a=t
            else:
                b=t
        w=(R*m*V*a**(m-1)+power//2)//power
        z=(R*(m-1)*a**m+power//2)//power
        return w,z,(T*a+V//2)//V

    # id, depth in selections, b, slope, cost, left, right, tangent
    out=[(0,0,0,0,0,0,0,0),(1,1,0,S,0,0,0,0)]
    @lru_cache(None)
    def visit(b,i):
        if not b:
            return 1
        if P*i<eta*R:
            return 0
        w,z,t=look(i)
        l=visit(b,w) if w<i else 0
        r=visit(b-1,z)
        if not r:
            return 0
        j,u,A=out[l][1],out[l][3],out[l][4]
        k,v,B=out[r][1],out[r][3],out[r][4]
        x=min(v,(p*T*u+eta*t*v)//(p*T+eta*t))
        total=(p*A+eta*(B+x))*small+eta*(v-x)*t**m
        C=-(-total//(P*small))
        if x*i<=C*R:
            return 0
        row=len(out)
        out.append((row,max(j+1,k),b,x,C,l,r,t))
        return row

    root=visit(L,R*L)
    need(root>=2,"positive root")
    reachable={root}
    for i,j,b,x,C,l,r,t in reversed(out[2:]):
        if i not in reachable:
            continue
        need(0<=l<i and 1<=r<i and 0<=t<=T,"predecessors")
        _,i1,b1,u,A,*_=out[l]
        _,i2,b2,v,B,*_=out[r]
        need(i1+1<=j and i2<=j and (not l or b1==b) and b2+1==b,"budgets")
        need(0<=x<=v<=S and C>=0 and p*T*(x-u)<=eta*t*(v-x),"slope")
        need((P*C-p*A-eta*(B+x))*small>=eta*(v-x)*t**m,"intercept")
        reachable.update((l,r))
    return [out[i] for i in sorted(reachable) if i>=2]


def run():
    sys.setrecursionlimit(10000)
    pairs=[]
    data=here/"groups.txt"
    for line in data.read_text().splitlines():
        k,m,n,R,L,p=map(int,line.split())
        need(k in (4,5) and 15<=m<=n<=179,"group limits")
        rows=vertices(m,p,L,R)
        i,j,b,x,C,l,r,t=rows[-1]
        need(b==L,"root budget")
        cost=L*x-C
        slack=S
        for M in range(m,n+1):
            h,c=corner(k,M)
            need(cutoff(k,M,c,p),"cutoff")
            need(cost>h,"line payoff")
            pairs.append((k,M))
            slack=min(slack,cost-h)
        print("lines",k,m,n,p,L,j,len(rows),cost,slack,flush=True)
    need(pairs==[(k,m) for k,r in [(4,15),(5,17)] for m in range(r,180)],"line ranges")
    exp=tuple(extra["tangents"]())
    for k in (4,5):
        for m in range(180,512):
            h,c=corner(k,m)
            l,r=0,P
            while r-l>1:
                t=(l+r)//2
                if cutoff(k,m,c,t):
                    l=t
                else:
                    r=t
            L=((29 if k==4 else 32)*m+50)//100
            z=extra["pivot"](m,L,k-1,l,P,exp)
            need(cutoff(k,m,c,l) and z>h,"pivotal")
            print("pivot",k,m,L,l,z,z-h)


if __name__=="__main__":
    run()
