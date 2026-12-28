"""Recheck the six-variable gate without using Lean or its price proof.

All arithmetic in this file is exact. Bits are numbered 1,...,6.
Run under Python 3.10+ with assertions enabled.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
import json


def mask(s):
    return sum(1 << (int(a)-1) for a in str(s))


facets = tuple(map(mask, "123 124 135 146 156 236 245 256 345 346".split()))
universe = range(64)
bits = (1,2,4,8,16,32)
zeros = {x for x in universe if any(x&f == x for f in facets)}


def check_intervals():
    # Lower endpoints, in the facet order stated in the paper.
    low = ["",4,5,6,56,36,25,26,45,34]
    cells = [(mask(a),f) for a,f in zip(low,facets)]
    cells += [(63-b,63-a) for a,b in cells]
    seen, count = set(), Counter()
    for a,b in cells:
        words = {x for x in universe if x&a == a and x&b == x}
        width = 6-(b^a).bit_count()
        yes = a not in zeros
        assert len(words) == 2**(6-width)
        assert all((x not in zeros)==yes for x in words)
        assert not seen.intersection(words)
        assert a.bit_count()==3 if yes else b.bit_count()==3
        seen.update(words)
        count[width] += 1
    assert seen == set(universe)
    return cells, sorted(count.items())


def missing_pairs():
    rows = []
    for u,v in combinations(bits,2):
        available = [f for f in facets if f&(u|v)==0]
        assert len(available)==2
        pool = [x for x in universe if x&(u|v)==0 and x.bit_count()==2]
        left = [x for x in pool if not any(x&f == x for f in available)]
        assert len(left)==1
        x = left[0]
        assert x in zeros
        for y in zeros:
            if y&(u|v)==0 and x&y==x:
                assert y==x
        digits = lambda y: "".join(str(i.bit_length()) for i in bits if i&y)
        rows.append([digits(u|v),digits(available[0]),digits(available[1]),digits(x)])
    return rows


def run_tree(word):
    value = {i.bit_length():bool(word&i) for i in bits}
    history = []
    def ask(i):
        assert i not in history
        history.append(i)
        return value[i]
    a,b = ask(1),ask(2)
    if not a and not b:
        out = ask(5) and ask(6) and (ask(3) or ask(4))
    elif a and b:
        out = ask(5) or ask(6) or (ask(3) and ask(4))
    elif a:
        out = (ask(4) or ask(6)) if ask(3) else (ask(4) and ask(5))
    else:
        out = (ask(4) or ask(5)) if ask(3) else (ask(4) and ask(6))
    assert out==(word not in zeros)
    asked = sum(1<<(i-1) for i in history)
    return word&asked, word|(63^asked)


def probability(x,p):
    return p**x.bit_count()*(1-p)**(6-x.bit_count())


def cost(cells,p):
    return sum((6-(b^a).bit_count())*p**a.bit_count()*(1-p)**(6-b.bit_count())
               for a,b in cells)


def exact(p):
    prices = {x:probability(x,p) for x in universe}
    @lru_cache(None)
    def dp(words):
        if len({x in zeros for x in words})==1:
            return Q(0)
        return sum(prices[x] for x in words)+min(
            dp(tuple(x for x in words if x&i))+dp(tuple(x for x in words if not x&i))
            for i in bits if len({x&i for x in words})==2)
    return dp(tuple(universe))


def partition_dp():
    """Independent optimization over disjoint monochromatic cells.
    Use a bit vector of length 64 for the set of uncovered words.
    """
    triples = {x:[] for x in universe}
    for free in universe:
        for a in universe:
            if a&free:
                continue
            b = a|free
            if (a in zeros)!=(b in zeros):
                continue
            words = [x for x in universe if x&a==a and x&b==x]
            assert len({x in zeros for x in words})==1
            enc = sum(1<<x for x in words)
            for x in words:
                triples[x].append((enc,len(words)*(6-free.bit_count())))
    @lru_cache(None)
    def dp(left):
        if not left:
            return 0
        x = (left&-left).bit_length()-1
        return min(weight+dp(left^cell) for cell,weight in triples[x] if cell&left==cell)
    z = sum(1<<x for x in zeros)
    return Q(dp(z)+dp(z^((1<<64)-1)),64)


def price_check(p):
    q = 1-p
    def price(x):
        return 6+Q(x.bit_count()-3,q) if x in zeros else 6+Q(3-x.bit_count(),p)
    flats, checked = 0, 0
    for pins in product((-1,0,1),repeat=6):
        mask = sum(i for i,b in zip(bits,pins) if b>=0)
        ones = sum(i for i,b in zip(bits,pins) if b==1)
        words = [x for x in universe if x&mask==ones]
        if len({x in zeros for x in words})!=1:
            continue
        weight = sum(probability(x,p) for x in words)
        paid = sum(price(x)*probability(x,p) for x in words)
        gap = weight*mask.bit_count()-paid
        deficit = ((3-(ones|(63^mask)).bit_count())/q if words[0] in zeros
                   else (ones.bit_count()-3)/p)
        assert gap==deficit*weight and gap>=0
        flats += gap==0
        checked += 1
    return [checked,flats]


def tradeoff():
    """Bellman recursion over all 3^6 faces, including constant faces."""
    costs, records = {}, []
    for size in range(6,-1,-1):
        for used in universe:
            if used.bit_count()!=size:
                continue
            for fixed in universe:
                if fixed&used != fixed:
                    continue
                words = [x for x in universe if x&used==fixed]
                y = sum(x not in zeros for x in words)
                stop = 10*min(y,len(words)-y)
                opts = [(i,len(words)+costs[used|i,fixed]+costs[used|i,fixed|i])
                        for i in bits if not i&used]
                opt = min([stop]+[v for i,v in opts])
                costs[used,fixed] = opt
                records.append([used,fixed,stop,opt,opts])
    assert len(costs)==3**6 and costs[0,0]==268
    assert {costs[i,j] for i in bits for j in (0,i)}=={102}
    for i,j in combinations(bits,2):
        for fixed in (0,i,j,i|j):
            assert costs[i|j,fixed] == (30 if fixed in (0,i|j) else 40)
    return records


def check():
    assert len(zeros)==32 and all((x in zeros) != (63-x in zeros) for x in universe)
    assert all((x in zeros or (x|i) not in zeros)
               for x in universe for i in bits if x&i==0)
    cells, histogram = check_intervals()
    tree = sorted({run_tree(x) for x in universe})
    unmatched = [(a,b) for a,b in tree if (a.bit_count() if a not in zeros
                                         else b.bit_count())!=3]
    assert unmatched==[(15,15),(48,48)]
    prob_tests=[]
    for p in map(Q,("1/20","1/5","1/3","2/5","1/2","3/5","2/3","4/5","19/20")):
        z=p*(1-p)
        sc=3+3*z+6*z*z
        assert cost(cells,p)==sc
        assert cost(tree,p)==exact(p)==sc+z*z
        prob_tests.append(dict(p=str(p),tree=str(sc+z*z),partition=str(sc),
                               gap=str(z*z),monochromatic_and_tight=price_check(p)))
    records = tradeoff()
    optimum = partition_dp()
    assert optimum == Q(33,8)
    return dict(intervals=cells,partition_widths=histogram, leaves=tree, exceptions=unmatched,
                missing=missing_pairs(), biases=prob_tests, root_penalized=records[-1],
                face_count=len(records), checked_actions=sum(len(r[-1]) for r in records),
                independent_partition=str(optimum))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("run without -O")
    print(json.dumps(check(),indent=2,sort_keys=True))
