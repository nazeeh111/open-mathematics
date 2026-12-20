"""Minimum cuts and activation tests on the two labelled prime tournaments."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("This program requires assertions")
side = run_path(str(Path(__file__).with_name("separator-side-check.py")))
data, endpoints, bit = (side[k] for k in ("data", "endpoints", "bit"))


def one(n, dual):
    g, total, delta = data(n)
    if dual:
        g = [row ^ (bit(n)-1) ^ bit(i) for i, row in enumerate(g)]
        delta = {(j,i):c for (i,j),c in delta.items()}
    d = sorted((row.bit_count(), i) for i, row in enumerate(g))
    # For any s-set, the boundary equals its degree sum minus s choose two.
    lens = {s:sum(t for t, _ in d[:s])-s*(s-1)//2 for s in range(3,n-2)}
    low = min(lens.values())
    assert [s for s in lens if lens[s] == low] == [3,n-3]
    assert d[2][0]<d[3][0] and d[n-4][0]<d[n-3][0]
    if not dual:
        print("order",n,"minimum by size",*lens.values())
    B = sorted(i for _,i in d[:3])
    F = [(b,a) for b in B for a in range(n) if a not in B and g[b] & bit(a)]
    assert len(F) == low
    A0 = sorted({a for _,a in F})
    E = sorted(set(range(n))-set(B)-set(A0))
    free = [x for x in A0 if any(g[x] & bit(y) for y in E)]
    assert free == [0,1,2]
    fixed = sorted(set(A0)-set(free))
    assert all(g[x] & bit(y) for x in E for y in fixed+B)
    order = free+fixed+B
    h = [sum(bit(j) for j,y in enumerate(order) if g[x] & bit(y)) for x in order]
    # See if a matching of size three exists from the pivots into the exterior.
    starts = [[x for x in E if g[i]&bit(x)] for i in free]
    assert any(len(set(s)) == 3 for s in product(*starts))
    print("dual",int(dual),"side",*B,"terminals",*A0,"base",total,
          "decreasing",sum(delta[e]<0 for e in F),"sum",sum(delta[e] for e in F))
    scored = []
    for choices in product(*[[-1]+[k for k in range(8) if not k&bit(i)] for i in free]):
        rows, marked = side["compress"](h,choices)
        P = endpoints(rows,marked)
        vals = []
        for b,a in F:
            i,j = order.index(b),order.index(a)
            v = 0 if marked&bit(j) else P[i][j] - int(marked==0)
            vals.append(v-P[j][i])
        scored.append((marked,vals))
    assert len(scored) == 125
    # Compare both labelled assignment counts and the coarse support relaxation.
    if dual:
        blocks = [list(range(i,i+3)) for i in range(3,n,3) if i in E]
        if n==27:
            blocks = blocks[:-2]+[blocks[-2]+blocks[-1]]
        blocks.reverse()
    else:
        blocks = [list(range(i,i+3)) for i in range(3,n,3) if i in E]
        if n==27:
            blocks = [blocks[0]+blocks[1]]+blocks[2:]
    assert sorted(x for block in blocks for x in block) == E
    assert all(g[x] & bit(y) for i,block in enumerate(blocks) for x in block
               for later in blocks[i+1:] for y in later)
    weights,_ = side["inventory"](g,blocks)
    records = list(product(*[[-1]+[k for k in range(8) if not k&bit(i)] for i in free]))
    assert set(weights) <= set(records)
    for k,e in enumerate(F):
        assert sum(weights[w]*a[k] for w,(_,a) in zip(records,scored)) == delta[e]
    v = [max(sum(a) for t,a in scored if t==s) for s in range(8)]
    # Empty, three singleton and four unrestricted large-support rays.
    rays = [(6*v[0]+6*(v[1]+v[2]+v[4])+2*(v[3]+v[5]+v[6]))]
    rays += [6*v[i]+sum(v[i|j] for j in (1,2,4) if i!=j) for i in (1,2,4)]
    rays += [6*v[i] for i in (3,5,6,7)]
    print("maxima",*v,"rays",*rays)
    print("arcs",*(f"{b}>{a}:{delta[b,a]}" for b,a in F),flush=True)


for n in (18,27):
    for dual in (False,True):
        one(n,dual)
