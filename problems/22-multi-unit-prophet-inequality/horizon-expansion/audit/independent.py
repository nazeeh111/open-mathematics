"""Independent upper hull, Poisson-CDF bounds and trial-law prophet for the pinned data."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
from collections import defaultdict
G, U, K = 64, 2**42, 575
S_BITS, E = 1280, 10**15
S = 1 << S_BITS
def up(a,b):
    return -(-a//b)
def hull(raw):
    points=[raw[0]]
    i=0
    while i<len(raw)-1:
        x,y=raw[i]
        i=max(range(i+1,len(raw)),key=lambda j:(F(raw[j][1]-y,raw[j][0]-x),raw[j][0]))
        points.append(raw[i])
    return points
def rows():
    data=Path("actions.txt").read_text().splitlines()
    assert len(data)==K
    for expected,line in enumerate(data,1):
        k,T,m,*xy=map(int,line.split())
        assert k==expected and 800<=T<=19400 and 2<=m<=1000 and len(xy)==2*m
        raw=list(zip(xy[0::2],xy[1::2]))
        assert raw[0][0]==0 and raw[-1][1]==U
        assert all(0<=x<X<=800*G and 0<=y<=Y<=U for (x,y),(X,Y) in zip(raw,raw[1:]))
        points=hull(raw)
        slopes=[F(G*(Y-y),X-x) for (x,y),(X,Y) in zip(points,points[1:])]+[F(0)]
        assert slopes[0]<=U and all(s>=t>=0 for s,t in zip(slopes,slopes[1:]))
        assert all(y+slopes[j]*(u-x)/G>=v for j,(x,y) in enumerate(points[:-1]) for u,v in raw if x<=u<=points[j+1][0])
        yield k,T,points,slopes
def main():
    data=list(rows())
    marked=defaultdict(dict)
    with open("hull.txt","w") as out:
        for k,T,points,slopes in data:
            print(k,T,len(points),*(a for p in points for a in p),file=out)
            for x,h in points[1:]:
                marked[x][k]=None
    print("All hulls checked.",flush=True)
    upper=sum(F((-1)**j,G**j*factorial(j)) for j in range(27))
    step=up(upper.numerator*S,upper.denominator)
    a=[0]*(K+1)
    base=S
    for i in range(800*G+1):
        mass,tail,loss=base,0,0
        knots=marked.get(i,{})
        for k in range(1,K+1):
            tail+=mass
            loss+=tail
            if k in knots:
                knots[k]=F(k*S-loss,S)
                assert 0<=knots[k]<=k
            if i<800*G:
                t=max(0, ((S-4*tail)*E)>>S_BITS)
                a[k]+=E-t**3//E**2
            else:
                a[k]+=up(12*G*E*loss,S)
            mass=up(mass*i,G*k)
        base=up(base*step,S)
        if i%10000==0: print("grid",i,flush=True)
    with open("alternative.txt","w") as out:
        for k,T,points,slopes in data:
            p=points[0][1]+sum(int(marked[x][k]*(slopes[j]-slopes[j+1])) for j,(x,y) in enumerate(points[1:]))
            print(k,T,p,a[k],file=out)
    print("Complete.",flush=True)
if __name__=="__main__":
    main()
