"""Independent coverage, charge checks and comparison by rational bounds.
Use the second C++ calculations to verify the local transition inequalities.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("enable assertions")
S = 1 << 46
B = 10**9


def data(filename):
    return [row.split() for row in Path(filename).read_text().splitlines()]


def cuts(lo, hi, intervals):
    next_m = lo
    for m, M in sorted(intervals):
        if next_m > hi:
            break
        assert m <= next_m, (next_m, m)
        next_m = max(next_m, M+1)
    assert next_m > hi, (next_m, hi)


def lower(k, m, K, M, c, output):
    # Enclose the first square root below and above on a dyadic lattice.
    # Charge and surplus tests use different intercepts.
    U = 1 << 68
    s = isqrt(k*m*U**2//(k+m))
    lo, hi = F(s, U), F(s+1, U)
    d, e = hi/m, hi/k
    base = 11750*lo/k - 1500*e*e - 10000*d*e - 10300*d*d
    assert 15015 + base > 0
    assert F(c, S) <= lo*(15250+base)/100000
    diff = lo*(15015+base)/100000 - F(output, S)
    assert diff >= 0, (k,m,K,M,output)
    maximum = F(isqrt(K*M*U**2//(K+M))+1, U)
    return B//400 + diff*B//maximum


def rectangles(inputs, outputs, counts, whole=True):
    assert 0 < len(inputs) == len(outputs) <= 100000
    enter, leave = defaultdict(list), defaultdict(list)
    special = []
    for i, (plan, row) in enumerate(zip(inputs, outputs), 1):
        k, K, m, M, R, span, s, n, *knots = map(int,plan)
        nr, c, v, bill = map(int,row)
        assert nr == i and min(v, bill) >= 0 and c > v + bill
        assert 13 <= m <= M <= 6000 and 4 <= R <= 128 and 40 <= span <= 300
        assert 5 <= k <= K <= 192000 and 1 <= s <= 1024
        assert 0 <= n <= 64 and len(knots) == 2*(1+n)
        assert 0 < knots[0] and knots[1] == 0 and max(knots[1::2]) <= 2*S
        assert knots[-2] < 1 << 30
        assert all(knots[j] < knots[j+2] and knots[j+1] <= knots[j+3]
                   for j in range(0, 2*n, 2))
        if k == K == 5 and m == M == 17:
            assert F(v + bill, S) < F(177, 500)
            special.append(i)
        low = lower(k, m, K, M, c, v+bill)
        counts["rectangles"].append((low, i))
        enter[k].append((i,m,M))
        leave[K+1].append(i)
    if not whole:
        return
    assert len(special) == 1
    print("Singleton below 177/500 at row", special[0])
    # Fix a selection budget. Update the interval union only at its changes.
    active = {}
    points = sorted({5,16,132000} | set(enter) | set(leave))
    total = 0
    for k, next_k in zip(points, points[1:]):
        if k >= 132000:
            break
        for i in leave[k]:
            del active[i]
        for i, m, M in enter[k]:
            active[i] = (m,M)
        last = 6000 if k <= 15 else 3000
        cuts(max(k//44+1,13), last, active.values())
        # The required region can only shrink as k increases within this interval.
        total += sum(last-max(j//44,12) for j in range(k,next_k))
    assert total == 198080628
    print("Pairs covered by the bounded comparison", total)


def spline_loss(c,mode,l,u,a,b):
    if mode=='S':
        # d_max e_min = 1/(u+a). The only irrational is the positive linear e term.
        d2=F(u,a*(u+a))
        e2=F(a,u*(u+a))
        base=15250-1500*e2-F(10000,u+a)-10300*d2
        assert max(0,F(100000*c,S)-base)**2<=11750**2*e2
    else:
        d2=min(F(b,1000*l)**2,F(b,3001000))
        e=F(1000-b,1000*u) if u else F(0)
        base=15250+11750*e-1500*e*e-10300*d2
        slack=base-F(100000*c,S)
        assert slack>=0 and slack**2>=d2*(10000*e)**2

def bands(inputs,outputs,counts):
    assert len(inputs)==len(outputs)==58
    ranges=[]
    small={}
    for i,(plan,row) in enumerate(zip(inputs,outputs),1):
        assert len(plan)==12 and row[:6]==[str(i),*plan[:5]]
        c,v,correction,bill,number,gap=map(int,row[6:])
        assert min(v,correction,bill)>=0 and 1<=number<=int(plan[8])
        assert gap==c-1024*(v+correction+bill) and 20000*gap>=47*S
        mode=plan[0]
        l,u,a,b=map(int,plan[1:5])
        if mode=='S':
            assert 5<=l<=u<=720 and a in (3001,6001) and b==0
            for k in range(l,u+1):
                small[k]=min(a,small.get(k,a))
            name='selection'
        else:
            assert mode=='D' and 24<=l<u<=90 and 0<=a<b<=1000
            ranges.append((l,u,a,b))
            name='bounded D'
        spline_loss(c,mode,l,u,a,b)
        counts[name].append((gap*B//S+15*(B//100000),i))
    assert all(small[k]<=(6001 if k<=15 else 3001) for k in range(5,721))
    assert 721*3001>24**2*(721+3001)
    # For each unit interval of D, the union of the applicable bands
    # has to include [0,min(1,(D+1)^2/3001)] in the selection fraction.
    for j in range(24,90):
        end=0
        for a,b in sorted((a,b) for l,u,a,b in ranges if l<=j and j+1<=u):
            if a<=end:end=max(end,b)
        assert end*3001>=1000*min(3001,(j+1)**2),(j,end)
    print("Continuous comparison for k in [5,720] and D in [24,90]")


def main(folder, rows, regions):
    counts = defaultdict(list)
    rectangles(data(folder/"rectangles.txt"), data(rows), counts)
    bands(data(folder/"bands.txt"), data(regions), counts)
    print("Group, count, lower bound in billionths, row")
    for name, vals in counts.items():
        print(name, len(vals), *min(vals), sep=", ")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
