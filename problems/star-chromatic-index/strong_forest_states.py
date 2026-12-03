"""Finite state closure for strong six-color insertion into a tree."""
from itertools import permutations, product, combinations
from functools import lru_cache

from strong_insertion import NAMES, fits, options, sites


PROFILES = list(sites()) + [(a,b,frozenset([v]),frozenset([v]))
                           for a,b in combinations(range(6),2) for v in NAMES-{a,b}]
STATES = [(frozenset(q), c) for q in combinations(range(6), 3) for c in q]
INDEX = {s: i for i,s in enumerate(STATES)}


def choices(site):
    a,b,left,_ = site
    if len(left) == 1:
        vacancy = next(iter(left))
        arms = frozenset((a,b))
        return [(p, (arms-{p})|{vacancy} if p in arms else arms, frozenset()) for p in NAMES]
    result = list(options(site, True))
    for p, a, stops in options(site, False):
        result.append((p, a, stops if len(stops) == 2 else frozenset()))
    return result


CHOICES = [choices(site) for site in PROFILES]
MOVES = [[(a,b,INDEX[frozenset((c,a,b)),a],INDEX[frozenset((c,a,b)),b])
          for a,b in permutations(NAMES-q,2)] for q,c in STATES]


def rename(site, pi):
    a,b,left,right = site
    if pi[a] > pi[b]:
        a,b,left,right = b,a,right,left
    return pi[a],pi[b],frozenset(pi[x] for x in left),frozenset(pi[x] for x in right)


def cherries():
    # Normalize the incoming triple and the distinguished edge.
    rows = [[o for o in choices if o[0] in (3,4,5) and 0 not in o[2]]
            for choices in CHOICES]
    failed = [(i,j) for i,row in enumerate(rows) for j,col in enumerate(rows)
              if not any(fits(l,r) for l in row for r in col)]
    assert len(failed) == 315
    profiles = {s:i for i,s in enumerate(PROFILES)}
    by_pair = {}
    for h,(q,c) in enumerate(STATES):
        pi = [c,*sorted(q-{c}),*sorted(NAMES-q)]
        ids = [profiles[rename(s,pi)] for s in PROFILES]
        for i,j in failed:
            pair = ids[i],ids[j]
            by_pair[pair] = by_pair.get(pair,0)|(1<<h)
    # Pairs absent from the dictionary have no failed incoming state.
    return {0,*by_pair.values()}


COLOR_MAPS = [[INDEX[frozenset(pi[x] for x in q),pi[c]] for q,c in STATES]
              for pi in permutations(range(6))]


def orbit(mask):
    bits = [i for i in range(60) if (mask>>i)&1]
    return {sum(1<<m[i] for i in bits) for m in COLOR_MAPS}


def representatives(masks):
    remaining=set(masks)
    while remaining:
        rep=remaining.pop()
        yield rep
        remaining.difference_update(orbit(rep))


def internal_rows(mask, child):
    """For each incoming state, a six-bit mask of rejected child assignments."""
    return [sum(1<<i for i,move in enumerate(row) if (mask>>move[child])&1)
            for row in MOVES]


def terminal_rows(choices):
    rows = []
    for (q,c),moves in zip(STATES,MOVES):
        rejected = 0
        for i,(a,b,_,_) in enumerate(moves):
            if not any(p == b and c not in stop and a not in stop
                       for p,_,stop in choices):
                rejected |= 1<<i
        rows.append(rejected)
    return rows


def closure():
    family = cherries()
    terminals = [terminal_rows(choices) for choices in CHOICES]
    counts = []
    while True:
        reps = list(representatives(family))
        counts.append((len(family),len(reps)))
        enlarged=set(family)
        right = [internal_rows(f,3) for f in family]+terminals
        for rep in reps:
            left = internal_rows(rep,2)
            new_masks = {sum(1<<h for h,(l,r) in enumerate(zip(left,y)) if l|r == 63)
                         for y in right}
            for mask in new_masks:
                if mask not in enlarged:
                    enlarged.update(orbit(mask))
        if enlarged == family:
            break
        family = enlarged
    assert counts == [(336,5),(2466,19),(2826,20)]
    assert max(f.bit_count() for f in family) == 12
    print('Reachable masks and color orbits per iteration:', counts)
    print('Maximum rejected incoming states:', 12)


def verify_root():
    def accepts(q,c,x,y):
        return any(p[0] in q-{c} and r[0] in q-{c} and
                   c not in p[2] and c not in r[2] and fits(p,r)
                   for p,r in product(x,y))
    # Two far pairs at the first terminal have intersection size 2, 1 or 0.
    reps = [(0,1,frozenset([2,3]),frozenset(pair)) for pair in [(2,3),(2,4),(4,5)]]
    reps.append((0,1,frozenset([2]),frozenset([2])))
    minimum = min(sum(accepts(q,c,choices(x),y) for q,c in STATES)
                  for x in reps for y in CHOICES)
    assert minimum == 30
    print('Minimum possible states supplied by the root:',minimum)
    # A singleton component has three cuts and no incoming interior edge.
    @lru_cache(None)
    def compatible_thirds(p,q):
        return sum(1<<i for i,z in enumerate(CHOICES) if any(fits(p,r) and fits(q,r) for r in z))
    for x in reps:
        for y in CHOICES:
            accepted=0
            for p,q in product(choices(x),y):
                if fits(p,q):
                    accepted |= compatible_thirds(p,q)
            assert accepted.bit_count() == len(PROFILES)
    print('Singleton roots with arbitrary mixed profiles verified')



if __name__ == '__main__':
    closure()
    verify_root()
