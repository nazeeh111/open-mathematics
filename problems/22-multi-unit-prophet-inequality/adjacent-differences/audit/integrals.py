"""Independent interval check of the two-choice limiting ratio.

The inputs are just the proposed times, rates, prices and intercepts.
For the lower bound, the live probabilities use the exact triangular
transition formula. Each affine line is compared on the full half-line.
For the upper bound, integrate the active affine pieces separately.
"""
from math import exp, expm1
from pathlib import Path

B = 1 << 220
Q = 10**14
LOW,HIGH = 83714008880000,83714008960000


def demand(t):
    if not t:
        raise ArithmeticError("audit")


def negexp(p,q):
    # Midpoint rational approximant with 2^69 substeps.
    # 0 <= t <= 160. The exponent lost relative to -t has magnitude
    # at most t^3/(8*2^138) < 10^-34. Squaring amplifies rounding by
    # at most 2 per step plus one unit of rounding at each stage.
    demand(q>0 and p>=0)
    if p>160*q:
        return 0,1
    x=q << 70
    l=(x-p)*B//(x+p)
    for _ in range(69):
        l=l*l >> 220
    return l, min(B,l+(1<<71)+B//10**34)


def data():
    seq=(Path(__file__).resolve().parent.parent/'anc'/'trial.txt').read_text().splitlines()
    n=int(seq[0])
    left=[tuple(map(int,row.split())) for row in seq[1:n+1]]
    right=[tuple(map(int,row.split())) for row in seq[n+1:]]
    demand(n==65536 and len(right)==n+1)
    return n,left,right


def flow(n,rates):
    # Scaled probability intervals for one and two slots, respectively.
    a=b=0
    c=d=B
    samples=[]
    for k in range(n,0,-1):
        x,y=rates[k-1]
        demand(0<x<y)
        la,ha=negexp((2*k-1)*x,n*n*Q)
        lb,hb=negexp((2*k-1)*y,n*n*Q)
        demand(la>hb)
        ma,mb=(la-hb)*y//(y-x),1+(ha-lb)*y//(y-x)
        e,f=(a*la+c*ma)//B,1+(b*ha+d*mb)//B
        g,h=c*lb//B,1+d*hb//B
        # Integrated slot occupancies, from the two balance equations.
        u=(a+c-f-h)*Q//x
        v=(c-h)*Q//y
        demand(u>0 and v>0)
        samples.extend([(x,u),(y,v)])
        a,b,c,d=e,f,g,h
    print('Closed transitions, integrated occupations verified.',flush=True)
    return sorted(samples)


def check_lines(mass):
    z=0.
    # At the end of a prefix, S denotes the selections in the prefix
    # (units 1/(QB)), T the remaining live mass (units 1/B).
    S,T=0,sum(t for a,t in mass)
    demand(T*Q>LOW*B)
    cnt=0
    for value,t in mass:
        S+=value*t
        T-=t
        if S>2*LOW*B or T*Q>=LOW*B:continue
        # Find an upper point for the maximizing tangent of beta B(s)-T s.
        D=LOW*B-T*Q
        z=max(1.e-9,value/Q)
        for _ in range(8):
            a=exp(-z)
            num=(expm1(-z)+z*a+D/(LOW*B) if z<.5 else (1+z)*a-T*Q/(LOW*B))
            z=max(.45*z,min(z+2,z+num/(z*a)))
        for slack in (40,200,1000,5000):
            m=round(Q*z)+slack
            u,v=negexp(m,Q)
            if LOW*(Q+m)*v<=T*Q*Q:break
        demand(LOW*(Q+m)*v<=T*Q*Q)
        demand((S-2*LOW*B)*Q*Q+LOW*u*(2*Q*Q+2*Q*m+m*m)>0)
        cnt+=1
    demand(S>2*LOW*B and T==0)
    print('Verified lower bound',LOW,'over',Q,'including',cnt,'interior tangencies.',flush=True)


def phi(intercept,slope,p,q):
    # Scaled indefinite tail integral at p/q.
    x=(p+q)*q*intercept+(2*q*q+2*p*q+p*p)*slope
    l,u=negexp(p,q)
    return x*l//(q*q),x*u//(q*q)+1


def lower_mean(rows):
    # First find the convex minorant in slope coordinates, then
    # restrict to nonnegative crossings.
    vals={}
    for f,g,u,v in rows:
        for s,c in ((f,u),(g,v)):
            vals[s]=min(vals.get(s,c),c)
    pts=[]
    for s,c in sorted(vals.items()):
        while len(pts)>1:
            i,a=pts[-2]
            j,b=pts[-1]
            if (b-a)*(s-j)<(c-b)*(j-i):break
            pts.pop()
        if pts and c>=pts[-1][1]:continue
        pts.append((s,c))
    # Confirm the interpolant is below all the trial endpoints.
    j=0
    for s,c in sorted(vals.items()):
        while j+1<len(pts) and pts[j+1][0]<=s:j+=1
        i,a=pts[j]
        if j+1==len(pts):
            demand(a<=c)
        else:
            u,b=pts[j+1]
            demand(a*(u-s)+b*(s-i)<=c*(u-i))
    demand(pts[0][0]==0)
    val=0
    for j,(s,c) in enumerate(pts):
        if j+1==len(pts):
            val+=B*(c+2*s)
        else:
            z,b=pts[j+1]
            val+=phi(c,s,c-b,z-s)[0]
        if j:
            z,b=pts[j-1]
            val-=phi(c,s,b-c,s-z)[1]
    print('Integrated envelope over',len(pts),'intervals. Lower floor at 1e-12:',val//(Q*B//10**12),flush=True)
    return val


def upper(n,rows):
    h=lower_mean(rows)
    # Integrate by parts against each visiting probability. The
    # primitive is bounded at nodes and by its chord plus curvature.
    r=s=a=b=0
    for k in range(n):
        x,y,u,v=rows[k]
        z,t,p,q=rows[k+1]
        width=2*k+1
        r+=4*width*(u+p)-8*n*n*(z-x)
        s+=4*width*(v+q)-8*n*n*(z+t-x-y)
        a=max(a,abs(r)+width*abs(u-p),abs(r-4*width*(u+p)+8*n*n*(z-x))+width*abs(u-p))
        b=max(b,abs(s)+width*abs(v-q),abs(s-4*width*(v+q)+8*n*n*(z+t-x-y))+width*abs(v-q))
    # No endpoint term for one slot.
    err=2*a+b+abs(s)
    online=8*n*n*(z+t)+err
    demand(online*B*Q < h*HIGH*8*n*n)
    demand((online*B*Q-h*LOW*8*n*n)*2*10**9 < 8*n*n*B*Q**2)
    print('Verified upper bound',HIGH,'over',Q,'and integrated error below 5e-10.')


if __name__=='__main__':
    n,rates,rows=data()
    check_lines(flow(n,rates))
    upper(n,rows)
