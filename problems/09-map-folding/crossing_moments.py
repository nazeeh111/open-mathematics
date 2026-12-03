"""Exact crossing-count histograms from intersections of alternating hinge events."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial

from page_shell import compatible, impose, model, relation


def ideal_count(vertices,edges,limit):
    """Exact topological count, or None when the polynomial work budget runs out."""
    before = {v:0 for v in vertices}
    for a,b in edges:
        before[b] |= 1<<a
    layer = {0:1}
    visited = 0
    for _ in vertices:
        visited += len(layer)
        if visited>limit:
            return None
        following = Counter()
        for done,count in layer.items():
            for v,dependencies in before.items():
                if not ((done>>v)&1 or dependencies&~done):
                    following[done|1<<v] += count
        layer = following
    return sum(layer.values())


def strict_maps(n,q,vertices,grid,extra,pins,local=(),prefix=()):
    """Strict maps to an ordered palette; pinned colors localize the extra arcs."""
    past = {v:i-len(prefix) for i,v in enumerate(prefix)}
    scheduled = [[] for _ in range(n)]
    window = 1
    for pair in local:
        cols = [v%n for v in pair]
        scheduled[max(cols)].append(pair)
        window = max(window,max(cols)-min(cols))
    def alternates(a,b,c,d):
        return a<c<b<d or c<a<d<b
    if not vertices:
        return int(not any(alternates(*(past[v] for v in pair)) for pair in local))
    palette = range(1,q+1)
    vertical = [[] for _ in range(n)]
    bridges = [[] for _ in range(n)]
    for a,b in grid:
        i,j = a%n,b%n
        if i==j:
            vertical[i].append((a//n,b//n))
        else:
            bridges[max(i,j)].append((a//n,i<j))
    present = set(vertices)
    total = 0
    for values in product(palette,repeat=len(pins)):
        fixed = dict(zip(pins,values))
        if any(fixed[a]>=fixed[b] for a,b in extra if a in fixed and b in fixed):
            continue
        low = dict.fromkeys(vertices,1)
        high = dict.fromkeys(vertices,q)
        for v,c in fixed.items():
            low[v] = high[v] = c
        for a,b in extra:
            if a in fixed:
                low[b] = max(low[b],fixed[a]+1)
            if b in fixed:
                high[a] = min(high[a],fixed[b]-1)
        old = {():1}
        for j in range(n):
            cells = [r*n+j for r in range(3)]
            domains = [range(low[v],high[v]+1) if v in present else (past[v],) for v in cells]
            new = {}
            for cols in product(*domains):
                if any(cols[r]>=cols[s] for r,s in vertical[j]):
                    continue
                for previous,count in old.items():
                    if j and not all((previous[-1][r]<cols[r] if east else cols[r]<previous[-1][r])
                                     for r,east in bridges[j]):
                        continue
                    full = previous+(cols,)
                    if any(alternates(*(full[-1-(j-v%n)][v//n] for v in pair)) for pair in scheduled[j]):
                        continue
                    key = full[-window:]
                    new[key] = new.get(key,0)+count
            old = new
            if not old:
                break
        total += sum(old.values())
    return total


def extension_count(n,grid,extra,pins,prefix=(),ideal_limit=None,local=()):
    index = {v:i for i,v in enumerate(prefix)}
    if any(b in index and (a not in index or index[a]>=index[b]) for a,b in (*grid,*extra)):
        return 0
    vertices = [v for v in range(3*n) if v not in index]
    grid = [(a,b) for a,b in grid if a not in index and b not in index]
    extra = [(a,b) for a,b in extra if a not in index and b not in index]
    if ideal_limit is None:
        ideal_limit = 16*(n+1)**2
    if ideal_limit and not local:
        count = ideal_count(vertices,grid+extra,ideal_limit)
        if count is not None:
            return count
    pins = sorted(set(pins).difference(index))
    assert all(a in pins or b in pins for a,b in extra)
    size = len(vertices)
    return sum((-1)**(size-q)*comb(size,q)*strict_maps(n,q,vertices,grid,extra,pins,local,prefix)
               for q in range(size+1))


class CrossingMoments:
    def __init__(self,n,labels,prefix=(),radius=None):
        self.n = n
        self.rows,pages = model(n,labels)
        self.grid = [e for p in pages for e in p]
        if self.rows is None:
            self.rows = relation(3*n,self.grid)
        self.prefix = tuple(prefix)
        self.local = []
        if radius is not None and radius<0:
            raise ValueError("radius must be nonnegative")
        if len(set(prefix))!=len(prefix) or any(v not in range(3*n) for v in prefix):
            raise ValueError("invalid prefix")
        self.events = []
        if self.rows is not None:
            for page in pages:
                for (a,b),(c,d) in combinations(page,2):
                    options = [o for o in ((a,c,b,d),(c,a,d,b)) if compatible(self.rows,o)]
                    if options:
                        gap = max(min(a%n,b%n)-max(c%n,d%n),min(c%n,d%n)-max(a%n,b%n),0)
                        if radius is not None and gap<=radius:
                            self.local.append((a,b,c,d))
                            continue
                        self.events.append(((a,b),options))
        self.binomial = []

    def binomial_moment(self,j):
        if self.rows is None:
            return 0
        total = 0
        for group in combinations(self.events,j):
            pins = {v for edge,_ in group for v in edge}
            for choices in product(*(opts for _,opts in group)):
                extra = [(a,b) for choice in choices for a,b in zip(choice,choice[1:])]
                rows = self.rows
                for a,b in extra:
                    rows = impose(rows,a,b)
                    if rows is None:
                        break
                if rows is not None:
                    total += extension_count(self.n,self.grid,extra,pins,self.prefix,local=self.local)
        return total

    def power(self,j):
        while len(self.binomial)<=j:
            self.binomial.append(self.binomial_moment(len(self.binomial)))
        # x^j = sum_k S(j,k) k! binom(x,k).
        stirling = [1]
        for _ in range(j):
            stirling = [0]+[k*stirling[k]+stirling[k-1] for k in range(1,len(stirling))]+[stirling[-1]]
        return sum(v*factorial(k)*self.binomial[k] for k,v in enumerate(stirling))


def linear_solve(matrix,rhs):
    a = [[Fraction(x) for x in row]+[Fraction(y)] for row,y in zip(matrix,rhs)]
    for i in range(len(a)):
        pivot = next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[pivot] = a[pivot],a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(len(a)):
            if j!=i and a[j][i]:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]


def recover(moment,maximum):
    """Positive weights make the first zero shifted norm an exact stopping test."""
    mu = [moment(0)]
    for d in range(maximum+1):
        while len(mu)<=2*d+1:
            mu.append(moment(len(mu)))
        matrix = [[mu[i+j+1] for j in range(d)] for i in range(d)]
        coeff = linear_solve(matrix,[-mu[d+i+1] for i in range(d)])+[Fraction(1)]
        if sum(c*mu[d+i+1] for i,c in enumerate(coeff)):
            continue
        values = [0]+[x for x in range(1,maximum+1) if not sum(c*x**i for i,c in enumerate(coeff))]
        assert len(values)==d+1
        weights = linear_solve([[x**j for x in values] for j in range(d+1)],mu[:d+1])
        assert all(x>=0 and x.denominator==1 for x in weights)
        return {x:int(w) for x,w in zip(values,weights) if w}
    raise AssertionError("support exceeds the event bound")


def histogram(n,labels,prefix=(),radius=None):
    counter = CrossingMoments(n,labels,prefix,radius)
    return recover(counter.power,len(counter.events))


def witness(n,labels):
    prefix = []
    if not histogram(n,labels).get(0):
        return None
    for _ in range(3*n):
        for v in range(3*n):
            if v not in prefix and histogram(n,labels,prefix+[v]).get(0):
                prefix.append(v)
                break
        else:
            raise AssertionError("positive prefix has no completion")
    return tuple(prefix)
