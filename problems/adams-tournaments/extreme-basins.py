"""Test each pivot in both orientations using all labelled reversal changes."""
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
get = run_path(str(Path(__file__).with_name("separator-side-check.py")))["data"]


def analyze(n, dual):
    g, base, change = get(n)
    if dual:
        g = [x ^ ((1 << n)-1) ^ (1 << i) for i,x in enumerate(g)]
        change = {(j,i):v for (i,j),v in change.items()}
    d = list(map(int.bit_count,g))
    assert len(change) == n*(n-1)//2
    assert all(g[i]>>j&1 for i,j in change)
    print("order",n,"dual",int(dual),"cycles",base,"degrees",*d)
    for root in (0,1,2):
        assert change[root,(root-1 if dual else root+1)%3] > 0
    print("x k min head_min no_source H decreasing_out decreasing_incident excess")
    stable = []
    for x,row in enumerate(g):
        u = [j for j in range(n) if row>>j&1]
        k = len(u)
        assert 0 < k < n-1
        incoming = all(any(g[j]>>i&1 for j in u) for i in u)
        low = min(d[j] for j in u)
        kind = 0
        if k >= 3 and incoming and low >= k:
            kind = 1 if all(d[j]==k for j in u) else 2
        outgoing = [change[x,j] for j in u]
        incident = [v for e,v in change.items() if x in e]
        assert len(incident) == n-1
        if min(incident) >= 0:
            stable.append(x)
        print(x,k,int(k==min(d)),low,int(incoming),kind,
              sum(v<0 for v in outgoing),sum(v<0 for v in incident),sum(outgoing))
    print("stable",len(stable),*stable)


for size in (18,27):
    for converse in (False,True):
        analyze(size,converse)
