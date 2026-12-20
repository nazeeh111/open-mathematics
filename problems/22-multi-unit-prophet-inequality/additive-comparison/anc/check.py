"""Exact two-sided comparisons for the additive and ratio optima.

Only Python integers and fractions enter the tests. The two slot counts
are encoded as the tens digit, the rejection budget as the units digit.
The policies and atoms are trial points, not asserted optimizers.
"""
from fractions import Fraction as Q
from itertools import accumulate
from math import comb
from pathlib import Path
from runpy import run_path

S = 10**13
CANDIDATES = {
    3: ({11:4785678243748,21:7185187244020},
        (3385557279137,5950850547363,8291318084019),
        (S,6028039695479,4683309783337)),
    4: ({11:5000000000000,12:3070541837532,21:6929458162468,22:5000000000000},
        (2562870921808,3548431426690,6451568573310,7437129078192),
        (S,6421536482216,5000000000000,3578463517784)),
    5: ({11:5105799640735,12:2870596534960,13:2281479842933,
         21:6444659675342,22:5302935648872,23:3791859333446},
        (2045187376689,2511238476556,3224106072796,4372410629036,
         6157058133781,6756780783161),
        (S,6669201418095,5759557387814,5078346666413,4282156962941,2804756538068)),
}


def distribution(n):
    cut, end, values = CANDIDATES[n]
    rates = {i:Q(v,S) for i,v in cut.items()}
    heights = [Q(x,S) for x in values]+[Q(0)]
    assert Q(1) == heights[0] and all(x>y for x,y in zip(heights,heights[1:]))
    points = [Q(0)]+[Q(x,S) for x in end]+[Q(1)]
    atoms = list(zip(heights,[b-a for a,b in zip(points,points[1:])]))
    assert len(atoms)==len(heights) and sum(p for _,p in atoms)==1
    assert all(p>0 for _,p in atoms)
    return rates, atoms


def benchmark(n,x):
    return 2-2*(1-x)**n-n*x*(1-x)**(n-1)


def derivative(n,x):
    return n*(1-x)**(n-2)*(1+(n-2)*x)


def trial(n,atoms):
    value = [Q(0)]*3
    for _ in range(n):
        value = [Q(0)]+[sum(p*max(v+value[j-1],value[j]) for v,p in atoms)
                         for j in (1,2)]
    top = Q(0)
    for x,(y,_),(z,_) in zip(accumulate(p for _,p in atoms),atoms,atoms[1:]):
        top += (y-z)*sum(min(j,2)*comb(n,j)*x**j*(1-x)**(n-j) for j in range(n+1))
    return top-value[2]


def visits(n,rates):
    entries = []
    pending = {20+n-2:Q(1)}
    while pending:
        code,weight = pending.popitem()
        j,b = divmod(code,10)
        if not j:
            continue
        if not b:
            entries.append((Q(1),j*weight))
            continue
        p = rates[code]
        assert 0<p<1
        entries.append((p,weight))
        for child,prob in [(code-10,p),(code-1,1-p)]:
            pending[child] = pending.get(child,Q(0))+weight*prob
    assert sum(p*w for p,w in entries)==2
    return entries


def certificate(n,rates):
    a = visits(n,rates)
    best = Q(0)
    cuts = sorted({Q(0),Q(1)} | set(rates.values()))
    for l,r in zip(cuts,cuts[1:]):
        # R(q)=c+dq on [l,r]. A tangent to B gives an upper bound
        # on B-R, sufficient to check at the endpoints of this cell.
        d = sum(w for p,w in a if p>=r)
        c = sum(p*w for p,w in a if p<=l)
        lo,hi = Q(0),Q(1)
        for _ in range(62):
            mid = (lo+hi)/2
            if derivative(n,mid) > d:
                lo = mid
            else:
                hi = mid
        for v in (l,r):
            assert c+d*v==sum(w*min(p,v) for p,w in a)
            upper = benchmark(n,lo)+derivative(n,lo)*(v-lo)
            assert upper >= benchmark(n,v)
            best = max(best,upper-c-d*v)
    return best


def enclose(l,h,digits):
    assert 0<l<=h
    d = 10**digits
    a,b = (l*d)//1,-((-h*d)//1)
    assert a<l*d<=h*d<b and b==a+1
    return a,b


def main():
    ratios = run_path(str(Path(__file__).with_name("ratios.py")))["verify"]()
    results = {}
    for n in range(3,6):
        rates,atoms = distribution(n)
        lo,hi = trial(n,atoms),certificate(n,rates)
        v,w = ratios[n]
        low, high = (n*(2*(1-w)-hi)/(n-2),n*(2*(1-v)-lo)/(n-2))
        results[n]=(lo,hi,low,high)
        print(n,"draws, A times 10^10 in",enclose(lo,hi,10),
              "scaled remainder times 10^6 in",enclose(low,high,6))
    assert results[4][3]<min(results[j][2] for j in (3,5))
    assert all(results[j][1]<results[j+1][0] and ratios[j+1][1]<ratios[j][0]
               for j in (3,4))
    print("Both losses increase. The scaled remainder has a strict minimum at four draws.")


if __name__=="__main__":
    main()
