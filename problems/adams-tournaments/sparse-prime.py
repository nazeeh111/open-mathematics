"""Prime family with one extra vertex and a short-range remainder.

All checks are finite supplements. Primeness uses closure of every pair.
"""
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")

base = Path(__file__).resolve().parent
matching = run_path(str(base/"span-basins.py"))["matching"]
old = run_path(str(base/"span-prime.py"))
Q, STEP, EXIT = (old[key] for key in ("Q","STEP","EXIT"))


def graph(b):
    assert b>=4 and b%2==0
    s = 11*b
    def beat(i,j):
        if i==s:
            return j<s//2
        if j==s:
            return not beat(j,i)
        x,u = divmod(i,11)
        y,v = divmod(j,11)
        if x==y:
            return (v-u)%11 in STEP
        if x<y:
            return not beat(j,i)
        return x==y+1 and (v-u)%11 in EXIT
    return [sum(1<<j for j in range(s+1) if beat(i,j)) for i in range(s+1)]


def audit(b):
    g = graph(b)
    n = len(g)
    full = (1<<n)-1
    s = n-1
    # Reversing block order and negating residues gives an anti-automorphism.
    dual = [11*(b-1-i//11)+(-i)%11 for i in range(s)]+[s]
    shift = [11*(i//11)+(i+1)%11 for i in range(s)]+[s]
    assert g[s].bit_count()==s//2
    for i,j in combinations(range(n),2):
        assert (g[i]>>j ^ g[j]>>i)&1
        if g[j]>>i&1:
            i,j=j,i
        assert g[i] & (full ^ g[j] ^ (1<<j))
        assert g[dual[j]]>>dual[i]&1
        assert g[shift[i]]>>shift[j]&1
        used = 1<<i
        stack = 1<<j
        while stack:
            t = stack & -stack
            used |= t
            stack = (stack | (g[t.bit_length()-1]^g[i])) & ~used
        assert used==full
    # Use the pivot first, then blocks from bottom to top.
    order = [s]+list(reversed(range(s)))
    up = [(x,y,0) for x,y in combinations(range(n),2) if g[order[x]]>>order[y]&1]
    assert max(y-x for x,y,_ in up if x)>0
    assert all(y-x<=21 for x,y,_ in up if x)
    m = max(matching(up,k) for k in range(n))
    assert m<=12
    scoreorder = sorted(range(n),key=lambda i:g[i].bit_count())
    rises = [(x,y) for x,y in combinations(range(n),2) if g[scoreorder[x]]>>scoreorder[y]&1]
    diameter = max(y-x for x,y in rises)
    assert diameter>=s//2-11
    # An ordinary vertex differs from the ordered residual tournament
    # in at most 10 + 2*3 comparisons. This controls every interval test.
    for i in range(s):
        assert ((g[i] ^ ((1<<s)-(2<<i))) & ((1<<s)-1)).bit_count()<=16
    print("blocks",b,"order",n,"verified pairs",n*(n-1)//2,"matching upper",m,
          "score rises",len(rises),"longest",diameter)


def interval_test():
    # All intervals of six orders, including the two clipped-center cases.
    g = graph(4)
    s = len(g)-1
    orders = []
    for r in (list(range(s)),list(reversed(range(s)))):
        for pos in (0,s//2,s):
            orders.append(r[:pos]+[s]+r[pos:])
    checked,clipped = 0,0
    for order in orders:
        pos = order.index(s)
        n = s+1
        rises = [(i,j) for i,j in combinations(range(n),2) if g[order[i]]>>order[j]&1]
        for a in range(n):
            for b in range(a,n):
                incidence = [0]*n
                for i,j in rises:
                    if i<=b and j>=a:
                        incidence[i] += 1
                        incidence[j] += 1
                h = max(incidence)
                z = min(b,max(a,pos))
                # Ranks in this check are zero based.
                if z>a:
                    assert z<=s//2+h
                if z<b:
                    assert z>=s//2-h
                clipped += abs(z-s//2)>h
                assert b-a<=5*h+40
                checked += 1
    assert clipped>0
    print("all intervals checked",checked,"requiring one-sided bounds",clipped)


if __name__=="__main__":
    old["check_block"]()
    interval_test()
    for blocks in (4,6,8,12):
        audit(blocks)
