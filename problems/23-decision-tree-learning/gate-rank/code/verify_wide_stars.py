"""Check the growing star construction and an explicit smaller instance."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import comb

from trees import demand
from verify_pair_votes import emit


def ceildiv(x, y):
    return (x+y-1)//y


def scale(u):
    """Exact integer arithmetic. Record bit lengths, never build the graph."""
    v = 1 << u
    t = u
    groups = ceildiv(v**(2*t), comb(v, t))
    m = groups*v
    b = groups*comb(v, t)
    H = m*(m-v)//2
    P = (m**4-1).bit_length()
    depth = u//3
    A = t*b*(2*u+2)+groups*(t-1)*(m-v)*(P+3)
    L = (A+3)*2**depth
    labels = H*(P+3)+t*b*(2*u+2)
    n = (labels+3)*2**depth-labels
    spokes = comb(v-1, t-1)
    demand(t > 32 and b >= v**(2*t) and b < v**(2*t)+v**t, 'rounding')
    demand((1 << P) >= m**4 and 1 << (P-1) < m**4, 'direct width')
    demand(H*(2**4) <= 1 << (P+1), 'exceptional direct probability')
    demand(spokes > t and 2*u*spokes >= m.bit_length()+5, 'old stars')
    demand(P+3 > 2*u+2, 'order')
    demand(H > L and n >= H, 'size comparison')
    # A rigorous lower bound on (log N)/L using only subsets of H-2.
    floor = ((H-2)//L).bit_length()-1
    demand(L*(1 << floor) <= H-2 < L*(2 << floor), 'entropy lower bound')
    emit(u=u, t=t, d=depth, group_bits=groups.bit_length(), direct_bits=H.bit_length(),
         spoke_bits=(t*b).bit_length(), log_s_bits=L.bit_length(), n_bits=n.bit_length(),
         direct_over_log_s=(H//L), price_log_ratio_lower=1+floor)


def levels():
    for u in (36, 42, 48, 60, 72, 96, 120, 150):
        scale(u)


def build(g, v, t):
    """An incidence table with disjoint integer names for the two types of vertex."""
    verts = list(range(g*v))
    stars = [set() for _ in verts]
    def link(i, j, idx):
        stars[i].add(idx)
        stars[j].add(idx)
    k = 0
    for i,j in combinations(verts, 2):
        if i//v != j//v:
            link(i, j, k)
            k += 1
    H = k
    for a in range(g):
        for subset in combinations(range(a*v,(a+1)*v),t):
            midpoint = len(stars)
            stars.append(set())
            for i in subset:
                link(i, midpoint, k)
                k += 1
    return [frozenset(p) for p in stars], H, k


def toy():
    # All possible tie rules are covered by enumerating subsets of
    # answered direct questions while each direct answer is one.
    for g,v,t in ((2,3,2),(2,4,2),(2,4,3)):
        rows, H, h = build(g,v,t)
        demand(all(sum(i in p for p in rows)==2 for i in range(h)), 'incidence')
        direct = frozenset(range(H))
        cases = 0
        for word in range(1 << H):
            done = {i for i in direct if (word>>i)&1}
            terms = [p-done for p in rows]
            demand(all(not a <= b and not b <= a for a,b in combinations(terms,2)),
                   'nonprime after fixing')
            if len(done)<H:
                width = max(map(len,terms))
                demand(all(x & direct for x in terms if len(x)==width), 'tie rule')
                cases += 1
        emit(groups=g, size=v, width=t, direct=H, edges=h, nonterminal_histories=cases)


def candidates():
    # For each new vertex choose a zero spoke. All other answers may
    # create only more zeros, which can only decrease the candidate set.
    for g,v,t in ((2,3,2),(2,4,3),(3,4,3),(2,5,4)):
        rows, H, h = build(g,v,t)
        hist = Counter()
        for misses in product(*[sorted(r) for r in rows[g*v:]]):
            zeros = set(misses)
            live = [j for j,p in enumerate(rows[:g*v]) if not p & zeros]
            count = Counter(i//v for i in live)
            demand(max(count.values(),default=0) < t, 'too many original candidates')
            hist[len(live)] += 1
        demand(sum(hist.values())==t**(g*comb(v,t)), 'missed record')
        emit(groups=g, size=v, width=t, direct=H, edges=h,
             ways=sum(hist.values()), candidates=hist)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=('scale','greedy','failed'))
    {'scale':levels,'greedy':toy,'failed':candidates}[cli.parse_args().mode]()
