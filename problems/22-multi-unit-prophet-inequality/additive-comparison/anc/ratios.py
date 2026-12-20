"""Bounds for the original ratio infima with two slots and 3, 4 or 5 draws.

Extends the four- and five-draw certificate in sharp-differences/anc/laws.py
at revision a1d24d869fa67e176c7826fff66db009b8b28e42.

Cutoffs and reward atoms are just trial points. The proof uses
separate universal coverage bounds and ordinary finite laws.
"""
from fractions import Fraction as Q
from math import comb

TRIALS = {
    3: ((31609481,), (62968605,), (47414221,76277870), (100000000,66652591),33347409),
    4: ((31218273,14891704), (62441883,48168125),
        (22850894,38814507,57433898,67636190),
        (137946949,100000000,90806999,62053050),29275732),
    5: ((38846074,16424275,7187992), (57382502,48685867,27827475),
        (11001216,21176004,34231553,43561591,54157884,60826679),
        (176243517,143197901,107695546,100000000,89205652,56802099),29410197)
}

def benchmark(n,p):
    return 2-2*(1-p)**n-n*p*(1-p)**(n-1)

def tangent(n,p,x):
    derivative=n*(1-p)**(n-2)*(1+(n-2)*p)
    return benchmark(n,p)+(x-p)*derivative

def guarantee(n,rows,knots):
    # Law-independent online acceptance masses by remaining slots and rejections.
    m=n-2
    entries=[]
    w={(2,m):Q(1)}
    for b in range(m,-1,-1):
        for j in [2,1]:
            mass=w.get((j,b),Q(0))
            prob=rows[j-1][b-1] if b>0 else Q(1)
            entries.append((prob,mass))
            s=(j-1,b)
            w[s]=w.get(s,Q(0))+prob*mass
            if b:
                s=(j,b-1)
                w[s]=w.get(s,Q(0))+(1-prob)*mass
    assert sum(x*y for x,y in entries)==2
    bounds=[sum(y for x,y in entries)/n]
    points=sorted({x for x,y in entries})
    assert len(points)==len(knots)+1 and points[0]>0
    for left,right,p in zip(points,points[1:],knots):
        for x in (left,right):
            upper=tangent(n,p,x)
            assert upper>=benchmark(n,x)>0
            coverage=sum(y*min(x,c) for c,y in entries)
            bounds.append(coverage/upper)
    return min(bounds)

def example(n,knots,values,c):
    # Replace the limiting credit by a new top layer of probability eps.
    eps=Q(1,10**14)
    probabilities=[eps]+knots+[Q(1)]
    rewards=[values[0]+c/eps]+values+[Q(0)]
    assert all(x<y for x,y in zip(probabilities,probabilities[1:]))
    assert all(x>y for x,y in zip(rewards,rewards[1:]))
    atoms=list(zip(rewards,[x-y for x,y in zip(probabilities,[Q(0)]+probabilities)]))
    assert sum(p for x,p in atoms)==1 and sum(x*p for x,p in atoms)>0
    v=[Q(0)]*3
    for _ in range(n):
        v=[Q(0)]+[sum(mass*max(z+v[j-1],v[j]) for z,mass in atoms)
                  for j in [1,2]]
    # In each layer at least one and at least two successes are paid.
    off=Q(0)
    for p,upper,lower in zip(probabilities,rewards,rewards[1:]):
        layer=sum(min(2,r)*comb(n,r)*p**r*(1-p)**(n-r) for r in range(1,n+1))
        assert layer==benchmark(n,p)
        off+=(upper-lower)*layer
    return v[2]/off

def verify():
    lo,hi={},{}
    den=10**8
    for n,trial in TRIALS.items():
        row1,row2,knots,slopes=([Q(v,den) for v in a] for a in trial[:4])
        lo[n]=guarantee(n,(row1,row2),knots)
        hi[n]=example(n,knots,slopes,Q(trial[4],den))
        assert 0<lo[n]<=hi[n]<1 and hi[n]-lo[n]<Q(1,10**6)
        print(n,"draws, ratio times",den,"between",lo[n]*den//1,-((-hi[n]*den)//1))
    assert 93365316<lo[3]*den<=hi[3]*den<93365317
    assert 90688051<lo[4]*den<=hi[4]*den<90688052
    assert 89184990<lo[5]*den<=hi[5]*den<89184991
    assert Q(1,125)<Q(1503060,den)<lo[4]-hi[5]<=hi[4]-lo[5]<Q(1503062,den)
    print("Four to five, adjacent drop between", (lo[4]-hi[5])*den//1,"and",
          -((lo[5]-hi[4])*den//1),"in units of 1/10^8")

    return {n: (lo[n],hi[n]) for n in lo}


if __name__=="__main__":
    verify()
