"""Small exhaustive tests of the matching count on finite examples.

These are regression tests for the identities, separate from the
certificate. They use exact fractions and no geometry or search helpers.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations,permutations,product
from math import comb,factorial,prod

if not __debug__:raise RuntimeError('assertions required')


def multinomial(values):
    return factorial(sum(values))//prod(factorial(v) for v in values)


def signature_identity():
    # All multisets of up to five copies on two widths and two roles.
    # The two-mark menu includes repeated types. Use both orders.
    types=list(product(range(2),repeat=2))
    sigs=[()]+[(x,) for x in types]+list(product(types,repeat=2))
    tested=0
    from itertools import combinations_with_replacement
    for n in range(1,6):
        for choices in combinations_with_replacement(sigs,n):
            by={}
            for s in choices:
                by.setdefault(None,Counter())[s[0] if s else None]+=1
                if s:by.setdefault(s[0],Counter())[s[1] if len(s)==2 else None]+=1
            ways=1
            for counts in by.values():
                size=[counts[None]]+[counts[k,0]+counts[k,1] for k in range(2)]
                ways*=multinomial(size)
                for k in range(2):ways*=comb(size[k+1],counts[k,1])
            assert ways==multinomial(Counter(choices).values())
            tested+=1
    print('width and role cancellation',tested,flush=True)


def deferred():
    # Two children, each reserving three ranks, consume two ranks each.
    # The second child sees the first child's released rank. Vary the
    # occupied subset and the number of spare places.
    tested=0
    for n in range(5,8):
        for i,j in product(range(3),repeat=2):
            a=tuple(u for u in range(3) if u!=i)
            later=tuple(x for x in range(n) if x not in a)[:3]
            b=tuple(u for pos,u in enumerate(later) if pos!=j)
            assert len(set(a+b))==4
            for h in range(5):
                role={u:int(r<h) for r,u in enumerate(a+b)}
                good=Counter()
                # The first L active places are in the new batch, the
                # rest are the preceding batch's second marks.
                for pi in permutations(range(n)):
                    if {pi[u] for u in a+b}!=set(range(4)):continue
                    v={pi[u]:r for u,r in role.items()}
                    for L in range(1,4):
                        good[L,sum(v[k] for k in range(L))]+=1
                for L in range(1,4):
                    for h0 in range(max(0,h-4+L),min(h,L)+1):
                        exact=Fraction(comb(L,h0)*comb(4-L,h-h0),comb(n,4)*comb(4,h))
                        assert exact==Fraction(good[L,h0],factorial(n))
                        tested+=1
    print('ordered releases and matching probabilities',tested,flush=True)


def delayed():
    # Two adjacent batches. The second mark sits in slot 1 or 2
    # depending on the first word. A local flag distinguishes the
    # remaining choice only if the first words are the same.
    def far(a,b):return (a-b)%7 in (2,3,4,5)
    # Distinguished letters 1 and 2 are confusable. The other half
    # of their joint pair has to provide separation.
    J=[(1,0),(1,3),(2,5)]
    assert all(far(a,c) or far(b,d) for (a,b),(c,d) in combinations(J,2))
    assert any(not far(a,c) for (a,b),(c,d) in combinations(J,2))
    total=0
    # The three steps contain first marks or final second marks, plus
    # a spare location. Swap the two active positions of the middle
    # step, which holds a first and a second mark.
    for flip in (0,1):
        records=[]
        for words in product(J,repeat=4):
            rights=[v[0] for v in words]
            places=[v[1] for v in words]
            if flip:places[1],places[2]=places[2],places[1]
            result=rights.copy()
            for first,second in zip(places[::2],places[1::2]):
                result.extend([first,second,0] if first==0 else [first,0,second])
            records.append(result)
        for x,y in combinations(records,2):
            assert any(far(a,b) for a,b in zip(x,y))
            total+=1
    print('moving second locations, unordered pairs',total,flush=True)


if __name__=='__main__':
    signature_identity()
    deferred()
    delayed()
