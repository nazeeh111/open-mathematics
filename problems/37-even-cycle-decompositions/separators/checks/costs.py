#!/usr/bin/env python3
"""Independent checks of the numerical lists, using only Python's standard library.
Run python3 -B checks/costs.py from the source directory.
Costs and orders are scaled by 20 and 2. Each reported configuration is
arithmetically allowed, with no claim its graph or optimum exists.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from typing import NamedTuple


class Component(NamedTuple):
    s: int
    b: int
    L: int
    q: int

    @property
    def tag(self):
        return self[:3]


class Group(NamedTuple):
    parts: tuple
    lam: int
    gam: int

    @property
    def k(self):
        return sum(c.q for c in self.parts) + 140 * (self.lam + self.gam - 1)

    @property
    def b(self):
        return sum(c.b for c in self.parts)

    @property
    def order(self):
        return sum(2*c.s + c.L for c in self.parts)

    @property
    def singleton(self):
        return any(c.s == 1 for c in self.parts)

    @property
    def tag(self):
        if len(self.parts) == 1:
            return (*self.parts[0].tag, self.lam)
        return (tuple(c.tag for c in self.parts), self.lam, self.gam)


# No table from the paper is used to generate the candidates.
# For nonsingletons require >=2 outside vertices. Enforce the simple-graph
# edge bound, the old cut lower bound and, only if requested, Mantel.
# All further rank/realizability obstructions are relaxed, apart from
# s-lambda odd for a single b=0,2 component and lambda <= cycle rank.
def component_pool(lam, gam, triangle_free, multi, extra=False):
    # k<=4 implies q<=11 for each component since all q are nonnegative.
    # q >= s-2+23b/20 (actual units) gives s<=13.
    # q<=11 gives s+4L+63b/20<=25 so L<=5 for s>=2.
    if multi:
        yield Component(1, 4, 0, 20 if gam else 48)
    for s in range(2 if multi else 4, 14):
        for b in range(4 if multi else 0, 2*s+3, 2):
            e = 2*s - b//2
            if not multi and b in (0,2) and (s-lam)%2 == 0:
                continue
            for L in range((25-s)//4+1):
                old_edges_lower = e - L
                if old_edges_lower > min(2*s-3, s*(s-1)//2):
                    continue
                if not lam and triangle_free and old_edges_lower > s*s//4:
                    continue
                if not lam and extra and s>=3 and b+2*L<8:
                    continue
                q = 20*s + 80*L + 63*b - 280
                if q<=220:
                    assert q>0
                    yield Component(s, b, L, q)


def group_pool(triangle_free, extra=False):
    for lam in (0, 1):
        for c in component_pool(lam, 0, triangle_free, False, extra):
            g = Group((c,), lam, 0)
            if g.k<=80 and lam<=c.s-c.b//2+1:
                yield g
    # lambda+gamma>=2 would exceed 4. With several components b>=4.
    for lam, gam in [(0,0),(1,0),(0,1)]:
        pool = tuple(component_pool(lam, gam, triangle_free, True, extra))
        def extend(parts, left, first=0):
            if len(parts)>=2 and sum(c.s for c in parts)>=4:
                if lam<=sum(c.s - c.b//2 + 1 for c in parts):
                    yield Group(parts, lam, gam)
            for i in range(first,len(pool)):
                c=pool[i]
                if c.q<=left:
                    yield from extend(parts+(c,),left-c.q,i)
        yield from extend((),220-140*(lam+gam))


U = tuple(group_pool(False))  # no triangle restriction
T = tuple(group_pool(True))   # triangle-free old interiors when lambda=0
E = tuple(group_pool(True, True))  # stronger b+2L condition for s>=3
assert set(E)<=set(T)<=set(U)
assert all(len(p)==len(set(p)) for p in (U,T,E))


def costs(pool):
    return {g.tag: Q(g.k,20) for g in pool}


def base_checks():
    negative=costs(g for g in U if g.k<0)
    zero=costs(g for g in U if g.k==0)
    print('Lower cut and parity tests, k<=4')
    print('group counts unrestricted, triangle-free, extra:',len(U),len(T),len(E))
    print('negative',negative,'zero',zero)
    assert negative=={(4,4,1,0):Q(-2,5),(5,0,3,0):-4,
                      (5,2,2,0):Q(-17,10),(7,0,3,0):-2}
    assert set(zero)=={(5,0,4,0),(9,0,3,0)}
    assert {g.tag for g in U if len(g.parts)==1 and g.lam}=={
        (4,0,3,1),(6,0,3,1)}
    for pool, expected_min in [(U,1),(T,Q(11,5)),(E,Q(11,5))]:
        assert min(Q(g.k,20) for g in pool if len(g.parts)>1)==expected_min
    assert min(Q(g.k,20) for g in E if g.b)==Q(11,5)
    assert costs(g for g in T if not g.b and g.parts[0].L!=3)=={
        (5,0,4,0):0,(7,0,4,0):2,(9,0,4,0):4,(5,0,5,0):4}
    print('Triangle-free single cross groups',costs(
        g for g in T if g.b and len(g.parts)==1))
    print('Triangle-free multi-groups',costs(g for g in T if len(g.parts)>1))
    lims={2:Q(3,10),4:Q(8,5),6:Q(39,10)}
    assert {b:min(Q(g.k,20) for g in T if len(g.parts)==1 and g.b==b)
            for b in lims}==lims
    assert all(g.b<=6 for g in T if len(g.parts)==1)
    assert min(g.k for g in T if g.b==2 and g.tag!=(7,2,2,0))==46
    # At most one negative group after excluding b=0,L=3. Under the
    # two-unbalanced-triangle hypothesis every other group is in T.
    # No order bound here. Only paid groups and extra trails matter.
    for debt in (g for g in U if g.k<0 and g.b):
        assert not any(not g.b and 0<g.k<=-debt.k for g in T)
        paid = [g for g in T if g.b and 0<=g.k<=-debt.k]
        poss=set()
        def pay(rest, left, first):
            if rest and cross_feasible((debt,)+rest):
                # No singletons fit. Use the sharper coefficients.
                total=(debt,)+rest
                assert all(not g.singleton for g in total)
                k=sum(g.k+7*g.b for g in total)
                if k<=0:
                    assert k==0
                    poss.add(tuple(g.tag for g in rest))
            for i in range(first,len(paid)):
                g=paid[i]
                if g.k<=left:
                    pay(rest+(g,),left-g.k,i)
        pay((),-debt.k,0)
        assert poss==({((7,2,2,0),)} if debt.b==2 else set())
        print('B<=0 negative',debt.tag,'possible paid cross groups',poss)
    # For all orders and B<=2 in the reduced triangle-free list,
    # every crossing group is single, and at least two are needed.
    cheap=[g for g in T if g.b and g.k<=40]
    assert all(len(g.parts)==1 for g in cheap)
    assert costs(g for g in cheap if g.k+7*g.b<=40)=={(7,2,2,0):Q(3,10)}
    assert min(g.k+7*g.b for g in cheap)==20


def cross_feasible(groups):
    # There are no loops between groups. Parallel edges are allowed.
    bs=[g.b for g in groups]
    return sum(bs)%2==0 and 2*max(bs,default=0)<=sum(bs)


def group_bags(pool, order, cap, first=0, used_negative=False):
    # Input pool sorted by cost. No surviving case can have >1 negative.
    # If present it must be first. Subsequent costs never decrease.
    if cap>=0:
        yield ()
    for i in range(first,len(pool)):
        g=pool[i]
        if g.k>cap:
            break
        if g.order>order or (used_negative and g.k<0):
            continue
        for tail in group_bags(pool,order-g.order,cap-g.k,i,used_negative or g.k<0):
            yield (g,)+tail


def trails(order, budget, min_j=4):
    if order==0:
        yield ()
    for j in range(min_j,order+1):
        k=20*(4*j-14)
        if k>budget:
            return
        for more in trails(order-j,budget-k,j):
            yield (j,)+more


def survivors(pool, m, t, delta, coeff=70):
    # coeff=70 gives the printed 7/2, 80 gives 4, None gives only
    # the coarse bound. No implicit cap on the number of groups.
    cap=20*(m+2*t-7*(delta+2))
    order=2*m-3*t
    out=set()
    for bag in group_bags(sorted(pool,key=lambda g:g.k),order,cap):
        if not cross_feasible(bag):
            continue
        if any(g.k<0 for g in bag) and any(g not in T and g.k>=0 for g in bag):
            continue
        budget=cap-sum(g.k for g in bag)
        left=order-sum(g.order for g in bag)
        cross=sum(g.b for g in bag)
        price=10
        if coeff is not None and not any(g.singleton for g in bag):
            budget-=7*cross
            price=coeff
        if budget<0:
            continue
        for x in range((min(left,budget//price) if cross else 0)+1):
            for closed in trails(left-x,budget-price*x):
                tags=tuple(sorted((g.tag for g in bag),key=str))
                out.add((tags,x,closed))
    return out


# Codes are only used in comparing the output after enumeration.
codes={'A':(5,0,4,0),'B':(7,0,4,0),'C':(9,0,4,0),'D':(9,0,3,0),
       'P':(5,2,2,0),'Q':(7,2,2,0),'R':(9,2,2,0)}
def scenario(name, pool, m, t, delta, expected, verbose=True):
    raw=survivors(pool,m,t,delta,None)
    final=survivors(pool,m,t,delta,70)
    assert final<=raw and final==survivors(pool,m,t,delta,80)
    wanted={(tuple(sorted((codes[ch] for ch in word if ch!='S'),key=str)),
             0,(4,)*word.count('S')) for word in expected}
    assert final==wanted,(name,m,t,final,wanted)
    if verbose:
        print(f'{name:10}  {m:2} {t}  B={m+2*t-7*(delta+2):2}  '
              f'coarse={len(raw):2}   survivors={",".join(expected) or "-"}')
    return raw-final


def check_apps():
    print('Legend (s,b,L,lambda)',codes,'S is a closed square')
    # Oddstar. A closed triangle rules out another unbalanced triangle
    # in the interior of a lambda=0 group by the shared-edge condition.
    # Only remove b=0,L=3 types already dealt with via replacement:
    # s<=11 if lambda=0, or s=4 at m<=21. Keep all others until checked.
    for m,t,expected in [
        (19,0,[]),(19,1,[]),(21,0,['AAA','APQ']),(21,1,[]),
        (23,0,['AAAS','AAB','AQQ'])]:
        base=T if t or m==23 else U
        pool=[g for g in base if not (g.b==0 and g.parts[0].L==3
              and ((not g.lam and g.parts[0].s<=11)
                   or (g.lam and g.parts[0].s==4 and m<=21)))]
        scenario('oddstar',pool,m,t,1,expected)
    # Evenstar. Equality leaves no paid groups and no negative groups.
    for m,t,expected in [(22,3,['AD']),(20,4,['AA'])]:
        scenario('evenstar',[g for g in U if g.k>=0],m,t,2,expected)
    # In expand (2) at t=0 only one surviving negative group could
    # contain s. Only b=0,L=3 negative groups have yet been excluded.
    scenario('expand(2)',[g for g in U if g.b or g.k>=0],19,0,1,[])
    # Expand. Keep size 13, lambda=0 until the order check.
    for m,t,expected in [
        (19,0,[]),(19,1,[]),(19,2,['AB','AAS','QQ']),
        (21,0,['AAA']),(21,1,[]),
        (21,2,['AC','AASS','ABS','BB','QQS','QR'])]:
        pool=[g for g in T if not (g.b==0 and g.parts[0].L==3
                                   and g.parts[0].s<=11)]
        rejects=scenario('expand',pool,m,t,1,expected)
        if m==21 and t==2:
            print('coarse only',sorted(rejects,key=str))
    # Independent local ledger check with all b=0,L=3 groups omitted.
    scenario('short list',[g for g in T if g.b or g.parts[0].L!=3],
             21,2,1,['AC','AASS','ABS','BB','QQS','QR'])
    # Removing the s=4,lambda=1 group really is needed at m=21,t=1.
    exceptional=survivors([g for g in T if g.b or g.parts[0].L!=3 or g.lam],
                            21,1,1)
    assert exceptional=={(((4,0,3,1),(5,0,4,0),(5,0,4,0)),0,())}
    print('Before 4-set replacement at (21,1):',exceptional)


def charges():
    # At m=22 a specified vertex can charge one negative, or zero, one,
    # two closed triangles. Two such visits force the joining edge into
    # a single common closed triangle. Scale gains by 20 as before.
    two_vertices=[]
    for (a,b),shared in product(product((-34,-8,0,1,2),repeat=2), range(2)):
        if (shared and min(a,b)<=0) or (max(a,b)==2 and not shared):
            continue
        t=max(a,0)+max(b,0)-shared
        gain=40*t-min(a,0)-min(b,0)
        two_vertices.append((gain,a,b,shared,t))
    assert [row for row in two_vertices if row[0]>=120]==[(120,2,2,1,3)]
    # At m=18,20 overcount by ignoring overlap between resources.
    grants=list(product((0,8,34,40,80),(0,8,34,40),(0,8,34,40)))
    assert max(map(sum,grants))<20*(28-18)
    assert [r for r in grants if sum(r)>=20*(28-20)]==[(80,40,40)]
    # m=19,21,23 and Delta>=3. Two specified vertices give at most
    # 8, after excluding uncharged seven-sets.
    assert max(2*4,2*2*2)<35-23
    print('Charge ceilings',max(two_vertices)[0]//20,max(map(sum,grants))//20)


def dense_small_sets():
    # Minimum triangle counts and K_2,3 characterization without invoking
    # an extremal theorem beyond this finite check.
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        triangles=[set(combinations(U,2)) for U in combinations(range(n),3)]
        free=[]
        tight=[]
        for k in range(len(pairs)+1):
            for es in combinations(pairs,k):
                edges=set(es)
                t=sum(x<=edges for x in triangles)
                if not t: free.append(k)
                if k==2*n-3: tight.append(t)
                if (n,k,t)==(5,6,0):
                    part={v for v in range(n) if sum(v in e for e in es)==3}
                    assert len(part)==2 and all(len(part&set(e))==1 for e in es)
        assert max(free)==n*n//4
        if n>=4: assert min(tight)==2
        print('old vertices, max triangle-free edges, min triangles at 2s-3:',
              n,max(free),min(tight))


if __name__=='__main__':
    if not __debug__:raise ValueError("run without -O")
    base_checks()
    charges()
    check_apps()
    dense_small_sets()
    print('All checks passed')
