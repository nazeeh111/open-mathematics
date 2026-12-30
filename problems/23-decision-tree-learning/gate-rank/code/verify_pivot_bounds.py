"""Finite checks for the pivot separation. All ranges are intentionally small.

None of the tiny instances purports to realize the asymptotic constants.
Proof arithmetic is checked symbolically in exponents where sizes are large.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

from flat import irreducible, multiply
from trees import bits, demand
from verify_matroid import emit


def color(K, names):
    return (sum(names) % (4*K+1), sum(x*x for x in names) % (8*K*K+1))


def differences():
    for K in (2,3,4,8,13,32,100):
        images = {}
        for x,y in permutations(range(1,2*K+1),2):
            u,v = (y-x)%(4*K+1), (y*y-x*x)%(8*K*K+1)
            demand((u,v) not in images, 'edge collision')
            a = u if u<=2*K else u-4*K-1
            b = v if v<=4*K*K else v-8*K*K-1
            demand(b%a==0 and b//a==x+y and a==y-x, 'lift')
            images[u,v] = (x,y)
        emit(test='colors', K=K, displacements=len(images))


def records(K, length, budget):
    """Every legal record including marked exceptions. Names start at one.

    Early and late names are contiguous here. The exchange argument is
    invariant under relabeling, so this uses one order on the local block.
    Both possible pivot ranks are allowed even when no child can force one.
    """
    events = Counter()
    for cut in (K-1, K, K+1):
        def visit(remaining, high, path, available):
            if len(path) == length:
                check(K, cut, path, events)
                return
            pos = K-len(high)
            choices = remaining[pos-1:pos+1]
            for marked in range(int(available>0)+1):
                for j in remaining if marked else choices:
                    rest = tuple(i for i in remaining if i!=j)
                    for bit in (0,1):
                        visit(rest, high | ({j} if bit else set()),
                              path+((j,bit,marked),), available-marked)
        visit(tuple(range(1,2*K+1)), set(), (), budget)
    emit(test='excursions', K=K, length=length, allowed=budget, **events)


def check(K, cut, path, events):
    remaining = set(range(1,2*K+1))
    S = set(range(1,cut+1))
    start = abs(cut-K)
    changes = outward = departures = marked = clean = 0
    active = None
    links = {}
    previous = None
    for j,bit,flag in path:
        prev = len(S)-K
        before = set(S)
        early = (j <= cut)
        if not flag:
            demand(not prev or (prev>0) == early, 'wrong side')
        if (not prev or abs(prev)==1) and not flag:
            side = sorted(x for x in remaining if (x<=cut)==early)
            allowed = side[-(1+abs(prev)):] if early else side[:1+abs(prev)]
            demand(j in allowed, 'not among nearest')
        marked += flag
        remaining.remove(j)
        if bit:
            S.add(j)
        else:
            S.discard(j)
        post = len(S)-K
        demand((prev==post)==(before==S), 'silent change')
        changes += int(post!=prev)
        if not prev and post:
            active = before, marked-flag
            departures += 1
        if prev and abs(post)>abs(prev):
            demand(flag, 'unmarked outward change')
            outward += 1
        if prev and not post and active is not None:
            old, mark = active
            if marked == mark:
                x, y = old-S, S-old
                demand(len(x)==len(y)==1 and max(x)<=cut<min(y), 'exchange')
                edge = color(K,old), color(K,S)
                demand(edge not in links, 'reused edge')
                links[edge] = 1
                if previous is not None:
                    demand(previous==edge[0], 'consecutive color')
                    events['successive'] += 1
                previous = edge[1]
                clean += 1
            else:
                previous = None
            active = None
    end = abs(len(S)-K)
    demand(changes+end==start+2*(departures+outward), 'change identity')
    demand(changes<=start+2*clean+4*marked+1, 'accounting')
    events['records'] += 1
    events['changed'] += changes
    events['clean'] += clean


def residues():
    # The first color itself can be correlated with the increments.
    # Only the differences from it are used.
    for q in (2,3,4,6):
        counts = Counter()
        for a in product(range(q), repeat=6):
            row = [sum(a[j] for j in range(3-i))+sum(a[j] for j in range(3,3+i))
                   for i in range(4)]
            counts[tuple((v-row[0])%q for v in row[1:])] += 1
        demand(len(counts)==q**3 and set(counts.values())=={q**3}, 'uniform increments')
        emit(test='residues', modulus=q, vectors=q**6, classes=len(counts), multiplicity=q**3)


def layouts():
    # Two polynomials of degree <2 over F8. Four named roles.
    # Compare whole graphs rather than only the role positions.
    size = 8
    irr = irreducible(3)
    times = [[multiply(i,j,irr) for j in range(size)] for i in range(size)]
    graphs, hits = [], Counter()
    invalid = 0
    for a,b,c,d in product(range(size),repeat=4):
        X = [a^times[b][i] for i in range(size)]
        graph = [times[times[x][x]][X[x]] ^ c ^ times[d][x] for x in range(size)]
        graphs.append(sum(1 << (x*size+y) for x,y in enumerate(graph)))
        if len(set(X[:4]))!=4:
            invalid += 1
        if X[0]!=X[1]:
            hits[(X[0],graph[X[0]],X[1],graph[X[1]])] += 1
    demand(len(hits)==size**3*(size-1) and set(hits.values())=={1}, 'two roles')
    hist = Counter((x & y).bit_count() for x,y in combinations(graphs,2))
    demand(max(hist)<=3 and sum(hist.values())==comb(size**4,2), 'intersection')
    emit(test='layouts', field=size, coefficientTuples=len(graphs), invalid=invalid,
         orderedPairs=len(hits), intersections=sorted(hist.items()))


def majority(xs):
    return 1 if sum(xs)>0 else -1


def amplify():
    trials = Counter()
    # A centered random sign with a prefix signal. Use unequal laws in
    # the three blocks and compare direct conditional means with the formula.
    laws = [[(F(1,2),-u),(F(1,2),u)] for u in (F(0),F(1,2),F(1))]
    laws.append([(F(1,4),F(-1)),(F(3,4),F(1,3))])
    for a,b,c in product(laws,repeat=3):
        moments = [sum(p*x*x for p,x in law) for law in (a,b,c)]
        got = F(0)
        for (p,x),(q,y),(r,z) in product(a,b,c):
            val = sum(majority((i,j,k))*(1+i*x)*(1+j*y)*(1+k*z)/8
                      for i,j,k in product((-1,1),repeat=3))
            demand(val==(x+y+z-x*y*z)/2, 'conditional majority')
            got += p*q*r*val*val
        u,v,w = moments
        demand(got==(u+v+w+u*v*w)/4, 'second moment')
        trials['laws'] += 1
    for D in range(1,202):
        count = 0
        gap = F(1,48*(D+1))
        while gap < 1:
            gap *= F(19,16)
            count += 1
        top = F(1,2)
        while top > F(1,2*(D+1)):
            top *= F(13,16)
            count += 1
        trials['heights'] += 1
        trials['maxheight'] = max(count,trials['maxheight'])
    emit(test='amplification', **trials)


def exponents():
    # Report lower bounds on log2(forced tests) minus log2(depth cap).
    # The positive log2(1+1/(2*k_h)) contribution is omitted.
    for variant, heights in [('explicit',(1,2,16,32,128)),('table',(151,152,160,256))]:
        for h in heights:
            e = 128*h if variant=='explicit' else h*h
            last = e-h - (24+14*(h-1))
            steps = [e-12-15*i for i in range(h)]
            if variant=='explicit':
                margin = last+sum(F(t-7,2) for t in steps)-F(e*h,4)
                demand(4*margin==113*h*h+429*h-40, 'explicit formula')
            else:
                margin = last+sum(t-512 for t in steps)-e*(h-10)
                demand(2*margin==7*h*h-1063*h-20, 'table formula')
            emit(test=variant, h=h, minAddressExponent=min(steps), margin=str(margin))


if __name__ == '__main__':
    modes = {'labels':differences, 'walks':lambda: records(6,5,1),
             'colors':residues, 'layouts':layouts, 'moments':amplify, 'bounds':exponents}
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=modes)
    modes[parser.parse_args().mode]()
