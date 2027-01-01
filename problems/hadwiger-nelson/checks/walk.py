"""Check a finite list obstruction directly, without colour-specific implications.

It has 188 unit steps. Coordinates are in a rational vector space spanned
by 1 and three explicitly specified positive square roots. Supersets of
the allowed lists are evaluated by outward-rounded interval arithmetic.
"""
from fractions import Fraction as Q
from math import isqrt
import json

# x = u + a sqrt(1-(499/1000)^2) + b sqrt(1-(1/4)^2)
#       + c sqrt(1-(751/2000)^2).
Y = (1,999,1499,2250,3001,501)
H = Q(1,2)
ROOTS = [1-Q(d,2000)**2 for d in (998,500,751)]


def require(condition):
    if not condition:
        raise ValueError('the finite list certificate failed')


def xy():
    p=(0,0,0)
    def mark(index):
        return p,Q(Y[index],2000)
    prev=mark(0)
    out=[prev]
    for n in range(47):
        word=((1,1),(2,2),(-3,3),(-3,4)) if n%2==0 else ((-3,3),(-3,2),(1,5),(2,0))
        for i,j in word:
            k=abs(i)-1
            w=list(p)
            w[k]+=1 if i>0 else -1
            p=tuple(w)
            cur=mark(j)
            require(ROOTS[k]+(cur[1]-prev[1])**2==1)
            out.append(cur)
            prev=cur
    return out


def enclose(coefficients):
    m=10**12
    lo=hi=Q(434,1000)
    for n,r in zip(coefficients,ROOTS):
        u=isqrt(m*m*r//1)
        t=[n*Q(u,m),n*Q(u+1,m)]
        lo+=min(t)
        hi+=max(t)
    return lo,hi


def allowed(p,q,y,w,v):
    # w <= half-width <= v. Use the larger h bound throughout this bin.
    h=min(Q(4331,10000),v-Q(484,1000))
    options=set()
    # Outside -4..3 the nearer horizontal end has magnitude >=
    # 4*.9-.4331 > 2.5.
    for i in range(-4,4):
        if q<min(w*i,v*i)-h or p>max(w*(i+1),v*(i+1))+h:
            continue
        j=i%2
        local=y-Q(3,4)*(i//2)+Q(j,4)
        k=local//H
        require(k*H<local<(k+1)*H)
        options.add(3*j+k%3)
    require(options)
    return options


def check():
    path=[(*enclose(p),y) for p,y in xy()]
    require(len(path)==189)
    require(all(Q(-5,2)<p<=q<Q(5,2) and 0<y<2 for p,q,y in path))
    bins=200
    stops=[]
    for i in range(bins):
        w=Q(9*bins+i,10*bins)
        v=w+Q(1,10*bins)
        reach=None
        for j,(p,q,y) in enumerate(path):
            choices=allowed(p,q,y,w,v)
            reach=choices if reach is None else {c for c in choices if reach-{c}}
            if not reach:
                stops.append(j)
                break
        require(not reach)
    return dict(points=len(path),steps=len(path)-1,width_bins=bins,
                first_impossible_step=[min(stops),max(stops)],
                terminal_x=[str(t) for t in path[-1][:2]])


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
