"""Exact upper bounds for weighted squared boundary sums at t=3/10."""
from pathlib import Path
from fractions import Fraction as F
import runpy

here = Path(__file__).resolve().parent
core = runpy.run_path(str(here / 'sparse-upper.py'))
masks = core['PAIR_MASKS']
six = [list(map(int, row.split())) for row in (here/'six-exact.txt').read_text().splitlines()]
B = {int(p[0])-8: int(p[1]) for line in (here/'joint-cut.txt').read_text().splitlines()
     if len(p := line.split()) == 2 and p[0].isdigit()}
t = F(3,10)
small = [1, 1/t+t, t**-2+2+49*t**2,
         max(t**-3+3/t+t*sum(r[i]**2 for i in (3,5,6))+t**3*r[7]**2 for r in six)]
for j in range(1,4):
    print('units', j, 'energy', small[j])
    assert small[j]**8 < 195472**j

frontiers = [list(map(int, row.split())) for row in (here/'six-cost-frontiers.txt').read_text().splitlines()]
# Two-unit events count twice across the four triples, all others at most once.
prefix = {}
for d,v,*_ in core['cases']():
    prefix[v] = max(prefix.get(v,0),d)
profiles = set()
for v in sorted(prefix):
    # For each total over triple coordinates retain the largest sum of squares.
    dp = {(0,0): 0}
    for i in range(4):
        h = [x for x,m in zip(v,masks) if not (m>>i)&1]
        lo = 1+sum(h)
        hi = max((r[7] for r in six if all(x < r[k] for x,k in zip(h,(3,5,6)))),default=0)
        nxt = {}
        price = {y:min(r[0] for r in frontiers if r[8]>=y and
                       all(x < r[k] for x,k in zip(h,(4,6,7)))) for y in range(lo,hi+1)}
        for (a,d),b in dp.items():
            for y in range(lo,hi+1):
                key = a+y,d+price[y]
                if key[1] <= 48 + prefix[v]:
                    nxt[key] = max(nxt.get(key,0),b+y*y)
        dp = nxt
    for (a,d),b in dp.items():
        profiles.add((sum(v),sum((1+x)**2 for x in v),a,b,d-prefix[v]))

for c in (28,29,30,31,32,36,40,48):
    best = F(0)
    for s,p,a,b,minimum in profiles:
        if minimum > c:
            continue
        full = min(B[c], B[c+8]-11-s-a)
        if full < a-3-s:
            continue
        energy = 100000000 + 36000000 + 810000*p + 72900*b + 6561*full**2
        best = max(energy,best)
    best = F(best,810000)
    if c<=29:
        assert best < 420 and best**2 < 195472
    print('cost', c, 'energy', best, 'passes', best**2 < 195472)
