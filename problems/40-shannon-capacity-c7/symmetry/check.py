#!/usr/bin/env python3
"""Eliminate the two order-three cases for an additive seven-cycle code.

No witnesses, solvers, precomputed tables or floating point are needed.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial

F = range(7)
ZERO = (0, 0, 0)
TRIPLES = tuple(product((-1, 0, 1), repeat=3))


def check(ok, key):
    if not ok:
        raise ValueError(key)


def add(x, y, t=1):
    return tuple((a+t*b) % 7 for a,b in zip(x,y,strict=True))


def times(x, t):
    return tuple(t*a % 7 for a in x)


@cache
def point(x):
    """Representative of a line, or None for the zero vector."""
    for a in x:
        if a:
            return times(x, pow(a, -1, 7))
    return None


def directions(n):
    return [x for x in product(F,repeat=n) if x == point(x)]


def transform(x):
    a,b,c = x
    return ((a+b+c) % 7, (a+2*b+4*c) % 7, (a+4*b+2*c) % 7)


def check_arithmetic():
    # theta lies in (3317/1000,3318/1000) by the increasing cubic there.
    poly = lambda a: a**3+7*1000*a**2-49*1000**2*a+49*1000**3
    check(poly(3317) < 0 < poly(3318), 'root isolation')
    for r,d in enumerate((2,5,7,10,13),1):
        check(7**(d+1-r)*1000**(d+1) > 3318**(d+1), ('rank',r))
    check(7**8*1000**13 > 3311**13, 'candidate rate')
    check(2**12*factorial(13) == 25505877196800, 'orbit size')
    check(len({transform(t) for t in TRIPLES}) == 27, 'triple transform')
    check(len(directions(3)) == 57 and len(directions(4)) == 400, 'line counts')


def three_types():
    # Start with every sorted triple of normalized columns. A common rescaling
    # of one residual coordinate multiplies all mixed parameters by a unit.
    letters = [(0,1)]+[(1,c) for c in F]
    cases = set()
    for cols in combinations_with_replacement(letters,3):
        options = []
        for swap in (False,True):
            for t in range(1,7):
                vals = []
                for a,b in cols:
                    if not a or not b:
                        vals.append((b,a) if swap else (a,b))
                    else:
                        vals.append((1,t*a*b % 7))
                options.append(tuple(sorted(vals)))
        cases.add(min(options))
    return sorted(cases)


def projection(cols):
    # R consists of possible triples of sums with zero residual component.
    choices = []
    for a,b in cols:
        choices.append([(s,a*u % 7,b*v % 7) for s,u,v in map(transform,TRIPLES)])
    R = set()
    zeros = 0
    for row in product(*choices):
        s,u,v = zip(*row,strict=True)
        if sum(u) % 7 or sum(v) % 7:
            continue
        if s == ZERO:
            zeros += 1
        R.add(s)
    check(zeros >= 1 and ZERO in R, 'origin')
    return R if zeros == 1 else None


def rank_three(R):
    """Largest number of fixed columns with no forbidden signed combination."""
    candidates = [v for v in product(F,repeat=3) if v not in R and v < times(v,-1)]
    counts = Counter()

    def extend(S, eligible, n):
        counts[n] += 1
        check(n < 4, 'possible fixed columns in rank three')
        for j,g in enumerate(eligible):
            V = S | {add(x,g,t) for t in (-1,1) for x in S}
            remaining = [v for v in eligible[j+1:] if all(add(x,v) not in R for x in V)]
            extend(V,remaining,n+1)

    extend({ZERO},candidates,0)
    return tuple(counts[k] for k in range(1,5))


def singular(R):
    all3 = set(product(F,repeat=3))
    counts = Counter()
    for v in directions(3):
        if any(times(v,t) in R for t in range(1,7)):
            continue
        enlarged = {add(x,v,t) for x in R for t in F}
        U = all3-enlarged
        check(len(U) % 7 == 0, 'cosets of a line')
        check(not any(add(x,y,-1) in U for x in U for y in U), 'triangle in quotient')
        counts[len(U)//7] += 1
    return dict(sorted(counts.items()))


def three():
    types = three_types()
    passed = []
    for cols in types:
        R = projection(cols)
        if R is None:
            continue
        check(all(times(t,-1) in R for t in R), 'signed closure')
        result = (tuple(y for _,y in cols),len(R),rank_three(R),singular(R))
        print('Three triples',result,flush=True)
        passed.append(result)
    check([(a,b,d) for a,b,c,d in passed] ==
          [((1,2,3),127,{0:18,4:2}), ((1,2,5),135,{0:16,2:2})], 'three-triple cases')
    print('Normalized triples',len(types),'survive the origin test',len(passed),flush=True)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True)) % 7


def centers():
    # Use A_i=3a_i and the fixed column x as in the paper.
    x,e = (1,0),(0,1)
    for other in combinations(product(range(1,4),range(1,7)),3):
        A = (e,*other)
        rows = tuple(zip(x,*A,strict=True))
        if len({tuple(dot(r,v) for r in rows) for v in product((0,1),repeat=5)}) == 32:
            yield A


def planes():
    # Generate two rows in reduced echelon form by their pivot positions.
    for i,j in combinations(range(4),2):
        for h in product(F, repeat=5-i-j):
            a,b = [[int(s==t) for s in range(4)] for t in (i,j)]
            data = iter(h)
            for k in range(i+1,4):
                if k != j:
                    a[k] = next(data)
            for k in range(j+1,4):
                b[k] = next(data)
            yield (tuple(b),*(point(add(a,b,t)) for t in F))


def four():
    all4 = directions(4)
    # For each nonzero v, the mask indexes the lines of c satisfying c.v=0.
    orth = {v:sum(1 << i for i,c in enumerate(all4) if dot(c,v)==0) for v in all4}
    check(all(w.bit_count()==57 for w in orth.values()), 'orthogonality masks')
    plane_list = list(planes())
    check(len(plane_list)==len(set(map(frozenset,plane_list)))==2850, 'plane count')
    check(all(len(set(s))==8 for s in plane_list), 'plane directions')
    options = defaultdict(list)
    for s,u,v in map(transform,TRIPLES):
        options[s].append((u,v))
    hist = Counter()
    full = (1<<len(all4))-1
    for A in centers():
        masks = dict.fromkeys(all4,0)
        n = 0
        eligible = 0
        ax,ay = zip(*A,strict=True)
        for t in product(F,repeat=4):
            if dot(ay,t) or dot(ax,t) not in (0,3,4):
                continue
            eligible += 1
            for row in product(*(options[i] for i in t)):
                u,v = map(point,zip(*row,strict=True))
                if u is None:
                    check(v is None and not any(t), 'centroid condition')
                    continue
                check(v is not None, 'equal supports')
                masks[u] |= orth[v]
                n += 1
        check(eligible==147, 'allowed sums')
        for plane in plane_list:
            excluded = 0
            for v in plane:
                excluded |= masks[v]
                if excluded==full:
                    break
            check(excluded==full, ('surviving parameters',A,plane))
        hist[n] += 1
    check(hist==Counter({i:8 for i in (32406,32706,32862,33192,33438)}),'centroid table')
    print('Four triples',sorted(hist.items()),'all 2850 planes and 400 lines eliminated per center')


if __name__ == '__main__':
    check_arithmetic()
    three()
    four()
