"""Test the marked rule at both ends of the two prime examples."""
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Enable assertions.")
data = run_path(str(Path(__file__).with_name("separator-side-check.py")))["data"]


def examine(n,dual):
    g,base,changes = data(n)
    if dual:
        g = [a ^ ((1<<n)-1) ^ (1<<v) for v,a in enumerate(g)]
        changes = {(j,i):delta for (i,j),delta in changes.items()}
    degrees = [a.bit_count() for a in g]
    d = min(degrees)
    assert 2*d <= n-1 and max(degrees) == n-1-d
    assert len(changes)==n*(n-1)//2
    assert all(g[i]>>j&1 for i,j in changes)
    print("order",n,"converse",int(dual),"base",base,"minimum",d)
    candidates = winners = 0
    for x,t in enumerate(degrees):
        if t!=d:
            continue
        v = [y for y in range(n) if g[x]>>y&1 and (g[x]&g[y]).bit_count()>=2]
        if not v:
            print("tail",x,"no eligible head")
            continue
        best = max(degrees[y] for y in v)
        for y in v:
            candidates += 1
            flag = int(degrees[y]==best)
            winners += flag
            print("tail",x,"head",y,"degree",degrees[y],
                  "common",(g[x]&g[y]).bit_count(),"chosen",flag,
                  "change",changes[x,y],"after",base+changes[x,y])
    print("eligible",candidates,"chosen",winners)


for n in [18,27]:
    for dual in (False,True):
        examine(n,dual)
