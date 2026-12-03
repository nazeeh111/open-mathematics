"""Two-copy tests of one six-site separability condition."""
from six_ancilla_moments import polynomial, key, fixed, inventories, tensor
from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
import six_ancilla_rank


def local(kind, d):
    if kind == 'swap': return ((1,1),(1,-1))
    if kind == 'ppt': return ((d,-1),(0,d*d-1))
    if kind == 'support': return ((1,0),(-1,d))
    if kind == 'omit': return ((1,0),(1,0))


def setup():
    types = list(inventories(6))
    pairs = sorted({key(t,k) for t in types for k in range(3)})
    known = {t:fixed(*t) for t in pairs}
    for k in (0,1,2,4,5,6):
        ind=key((0,6-k,0,k),0)
        v=F(1,36*2**min(k,6-k))
        assert known[ind] in (None,v)
        known[ind]=v
    free = [pair for pair in pairs if known[pair] is None]
    systems = [('swap',)*3,('ppt',)*3,('support',)*3,
               ('ppt','swap','omit'), ('swap','ppt','omit'),
               ('swap','omit','ppt'), ('ppt','omit','swap')]
    rows={}
    def add(label,co):
        v=[co.get(t,0) for t in free]
        c=sum((a*known[t] for t,a in co.items() if known[t] is not None), F())
        if not any(v) and c>=0: return
        rows[label]=(c,v)
    for bi,tr,out in systems:
        joint=tensor(local(bi,2),local(tr,3));ext=local(out,6)
        for t,k in product(types,range(3)):
            left=polynomial(t,joint)
            right=Counter()
            for a,b in product(range(2),repeat=2):
                right[a+b]+=ext[int(k>0)][a]*ext[int(k>1)][b]
            co=Counter()
            for u,c in left.items():
                for j,m in right.items():co[key(u,j)]+=c*m
            add((bi,tr,out,t,k),co)
    for t in types:
        a,b,c,d=t
        k,l=c+d,b+d
        for mode,factor,other in (("bit",2**k,(6-l,l,0,0)),("trit",3**l,(6-k,0,k,0))):
            if (mode=="bit" and k>2) or (mode=="trit" and l>2): continue
            co=Counter({key(t,0):factor});co[key(other,0)]-=1
            for sign in (1,-1):
                add((mode,sign,t),{k:sign*v for k,v in co.items()})
    return free,rows



def main():
    free, rows = setup()
    values = tuple(map(F, Path(__file__).with_name('single_separable_moments.txt').read_text().split()))
    assert len(values) == len(free) == 61
    assert all(0 < v <= 1 for v in values)
    assert all(c + sum(a*v for a,v in zip(coeff, values)) >= 0
               for c,coeff in rows.values())
    p = {key(t,k):fixed(*key(t,k)) for t,k in product(inventories(6),range(3))}
    p.update(zip(free,values))
    for k in (0,1,2,4,5,6):
        p[key((0,6-k,0,k),0)] = F(1,36*2**min(k,6-k))
    for t in inventories(6):
        a,b,c,d = t
        k,l = c+d,b+d
        branch_lower = F(1,36*2**min(k,6-k)*3**min(l,6-l))
        assert p[key(t,2)] >= branch_lower
    # The six-trit marginal would be a normalized rank-36 projector.
    six_ancilla_rank.RANK = 36
    six_ancilla_rank.test_rank_marginal(p)
    six_ancilla_rank.test_reduction(p)
    six_ancilla_rank.test_filters(p)
    for kind in ("swap","ppt","support"):
        (s,t),(u,v) = local(kind,6)
        determinant = s*v-t*u
        for w,x,y,z in tensor(local(kind,2),local(kind,3)):
            a = w + F(9*x+16*y,35)
            b = z + F(16*x+9*y,35)
            assert (v*a-u*b)/determinant >= 0
            assert (s*b-t*a)/determinant >= 0
    print("61 rational moments pass single-set purity, hybrid PPT, decoupling, pinching and rank-36 tests.")


if __name__ == '__main__':
    main()
