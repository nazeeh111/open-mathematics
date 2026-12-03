"""Recover bounded disjoint XOR factors, up to an overall bit, from membership queries."""
from itertools import combinations
from math import ceil, log
import random


def recover(oracle, n, width, failure=1/3, *, rng=None, exact_small=True):
    """Return (offset, [(coordinate tuple, normalized truth table), ...]).

    Guaranteed for distance at most 2^(-width-5) from such a decomposition.
    None signals an oversized component. Outside the promise results may be inaccurate.
    """
    if n < 0 or width < 1 or not 0 < failure < 1:
        raise ValueError("invalid dimensions or confidence")
    rng = random.Random() if rng is None else rng
    width = min(width, max(1,n))
    gap = 2**(-width)
    edge_samples = ceil(8*log(6*(n+1)**2/failure)/gap**2)
    entry_samples = ceil(8*log(6*(n+1)*(1<<width)/failure))
    def points(budget):
        if exact_small and (1<<n) <= budget:
            return range(1<<n)
        return (rng.getrandbits(n) for _ in range(budget))
    parent = list(range(n))
    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for i,j in combinations(range(n),2):
        a,b = 1<<i,1<<j
        ones = total = 0
        for x in points(edge_samples):
            ones += oracle(x)^oracle(x^a)^oracle(x^b)^oracle(x^a^b)
            total += 1
        if 2*ones > gap*total:
            parent[root(i)] = root(j)
    groups = {}
    for i in range(n):
        groups.setdefault(root(i),[]).append(i)
    if any(len(g)>width for g in groups.values()):
        return None
    factors = []
    for coords in groups.values():
        mask = sum(1<<i for i in coords)
        table = [0]
        for z in range(1,1<<len(coords)):
            word = sum(((z>>j)&1)<<i for j,i in enumerate(coords))
            ones = total = 0
            for x in points(entry_samples):
                base = x & ~mask
                ones += oracle(base)^oracle(base|word)
                total += 1
            table.append(int(2*ones>total))
        factors.append((tuple(coords),tuple(table)))
    def normalized(x):
        result = 0
        for coords,table in factors:
            result ^= table[sum(((x>>i)&1)<<j for j,i in enumerate(coords))]
        return result
    ones = total = 0
    for x in points(entry_samples):
        ones += oracle(x)^normalized(x)
        total += 1
    return int(2*ones>total),factors


def compile_factors(offset, factors, leaves, epsilon):
    """Unfold the sequential deadline policies to an ordinary coordinate tree."""
    from fractions import Fraction
    from functools import lru_cache
    from orbit_learner import Tree
    if leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid comparator budget or error")
    deadline = (ceil(4*leaves/Fraction(epsilon))-1).bit_length()
    policies = []
    for coords, table in factors:
        coords, table = tuple(coords), tuple(table)
        if len(table) != 1<<len(coords):
            raise ValueError("wrong truth table length")
        policies.append(_policy(coords,table))

    # At most 4D distinct queries on any output path. The stack avoids a
    # recursion limit when many constant factors have to be passed.
    actions = [('visit',0,offset,0,0,4*deadline)]
    built = []
    while actions:
        op,*state = actions.pop()
        if op == 'join':
            one,zero=built.pop(),built.pop()
            built.append(Tree(bit=state[0],zero=zero,one=one))
            continue
        i,parity,known,values,left=state
        while i<len(policies):
            coords,plan=policies[i]
            label,axis=plan(known,values)
            if axis is not None:
                break
            parity ^= label
            i+=1
            known=values=0
        if i==len(policies) or left==0:
            built.append(Tree(label=parity if i==len(policies) else 0))
            continue
        mask=1<<axis
        actions.extend([('join',coords[axis]),
                        ('visit',i,parity,known|mask,values|mask,left-1),
                        ('visit',i,parity,known|mask,values,left-1)])
    return built.pop()


def _policy(coords,table):
    from functools import lru_cache
    b=len(coords)
    @lru_cache(None)
    def fit(known,values,t):
        rows=[table[z] for z in range(1<<b) if z&known==values]
        if min(rows)==max(rows):
            return len(rows),None,rows[0]
        if not t:
            return 0,None,None
        best=-1
        for i in range(b):
            mask=1<<i
            if known&mask:
                continue
            score=(fit(known|mask,values,t-1)[0]+
                   fit(known|mask,values|mask,t-1)[0])
            if score>best:
                best,axis=score,i
        return best,axis,None

    @lru_cache(None)
    def action(cache,word):
        budget=min(1,b)
        while True:
            known=values=0
            for remaining in range(budget,-1,-1):
                _,axis,label=fit(known,values,remaining)
                if label is not None:
                    return label,None
                if axis is None:
                    break
                mask=1<<axis
                if not cache&mask:
                    return None,axis
                known |= mask
                values |= word&mask
            if budget==b:
                raise AssertionError("full-depth policy did not certify")
            budget=min(2*budget,b)
    return coords,action


def learn(oracle,n,width,leaves,epsilon,*,rng=None,failure=1/3):
    """Proper learner under the near-disjoint-XOR promise in xor-deadlines.md."""
    from orbit_learner import Tree
    result=recover(oracle,n,width,failure,rng=rng)
    if result is None:
        return Tree(label=0)
    return compile_factors(*result,leaves,epsilon)
