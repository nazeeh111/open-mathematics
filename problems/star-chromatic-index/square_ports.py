"""Exhaust the three-port boundary for subdivision of a triangle edge."""
from functools import lru_cache
from itertools import combinations, product
from pilot import accepts_constraints, named_constraints

PORTS = (0, 1, 2)
COLORS = range(6)


def subsets(items, size=None):
    sizes = range(len(items)+1) if size is None else (size,)
    return [part for n in sizes for part in combinations(sorted(items), n)]


@lru_cache(None)
def core_words(n, ends, spokes):
    edges = [(i, 4+ends[i]) for i in PORTS] + [(i, (i+1)%n) for i in range(n)]
    constraints = named_constraints(edges)
    return [word for word in product(COLORS, repeat=n)
            if accepts_constraints(constraints, spokes+word)]


@lru_cache(None)
def word_mask(n, ends, spokes, i, flanks, active, blocked):
    """Bit j represents the jth internally valid word in core_words."""
    result = 0
    for j, word in enumerate(core_words(n, ends, spokes)):
        for offset, step in ((0,1), (-1,-1)):
            t = word[(i+offset)%n]
            next_color = word[(i+offset+step)%n]
            neighbor = (i+step)%n
            same_spoke = neighbor < 3 and spokes[i] == spokes[neighbor]
            if t in active or t in blocked or (t in flanks and (next_color == spokes[i] or same_spoke)):
                break
        else:
            result |= 1 << j
    return result


def profiles(ends, spokes, i):
    used = {spokes[j] for j in PORTS if ends[i] == ends[j]}
    for f in subsets(set(COLORS)-used):
        if len(f) <= 3-len(used):
            for a in subsets(f):
                yield f, a


def fits(n, ends, spokes, flanks, active, links):
    remaining = -1
    for i in PORTS:
        blocked = tuple(sorted({t for j in PORTS if i!=j and spokes[i]==spokes[j]
                                for t in links[i][j]}))
        remaining &= word_mask(n, ends, spokes, i, flanks[i], active[i], blocked)
        if not remaining:
            return False
    return True


NO_LINKS = tuple(tuple(() for _ in PORTS) for _ in PORTS)


def possible_links(ends, spokes, flanks, active):
    return tuple(tuple(tuple(t for t in flanks[i] if ends[i]!=ends[j] and t in flanks[j]
                             and ((t in active[i]) == (spokes[i] in flanks[j]))
                             and ((t in active[j]) == (spokes[j] in flanks[i])))
                       for j in PORTS) for i in PORTS)


def link_cases(ends, possible):
    vertices = sorted(set(ends))
    candidates = []
    for u,v in combinations(vertices,2):
        shared = set.intersection(*(set(possible[i][j]) for i in PORTS for j in PORTS
                                    if ends[i]==u and ends[j]==v))
        candidates.extend((u,v,t) for t in shared)
    for selected in subsets(candidates):
        incidences = [(v,t) for u,w,t in selected for v in (u,w)]
        if len(incidences) != len(set(incidences)):
            continue
        yield tuple(tuple(tuple(t for u,v,t in selected if {u,v}=={ends[i],ends[j]})
                          for j in PORTS) for i in PORTS)


def alternative_sets(ends, spokes, flanks, active, links, i):
    reserved = {spokes[j] for j in PORTS if ends[j]==ends[i]}
    known = {t for j in PORTS for t in links[i][j]}
    second = {c for j in PORTS for t in links[i][j] for c in flanks[j] if c!=t}
    candidates = set(COLORS)-set(flanks[i])-reserved-second
    unknown_slots = 2*(len(flanks[i])-len(known))
    occupied = len(set(active[i])-known)
    guaranteed = max(0, len(candidates)-unknown_slots+occupied)
    return subsets(candidates, guaranteed)


def repair(ends, spokes, flanks, active, links):
    options = [alternative_sets(ends,spokes,flanks,active,links,i) for i in PORTS]
    tests = 0
    for alternatives in product(*options):
        tests += 1
        for new in product(*[(spokes[i],)+alternatives[i] for i in PORTS]):
            if sum(a!=b for a,b in zip(new,spokes)) > 2:
                continue
            new_active = tuple(active[i] if new[i]==spokes[i] else () for i in PORTS)
            if fits(4,ends,new,flanks,new_active,links):
                break
        else:
            raise AssertionError((ends,spokes,flanks,active,links,alternatives))
    return tests


def check(ends, spokes):
    repairs = tests = 0
    for profile in product(*(profiles(ends,spokes,i) for i in PORTS)):
        flanks, active = zip(*profile)
        if any(ends[i]==ends[j] and flanks[i]!=flanks[j] for i,j in combinations(PORTS,2)):
            continue
        if not fits(3,ends,spokes,flanks,active,NO_LINKS):
            continue
        possible = possible_links(ends,spokes,flanks,active)
        if fits(4,ends,spokes,flanks,active,possible):
            continue
        for links in link_cases(ends,possible):
            if fits(3,ends,spokes,flanks,active,links) and not fits(4,ends,spokes,flanks,active,links):
                repairs += 1
                tests += repair(ends,spokes,flanks,active,links)
    return repairs, tests


if __name__ == '__main__':
    totals = [0,0]
    for ends in ((0,1,2),(0,0,1),(0,1,0),(0,0,0)):
        for spokes in ((0,1,2),(0,0,1),(0,1,1),(0,1,0),(0,0,0)):
            if all(ends[i]!=ends[j] or spokes[i]!=spokes[j] for i,j in combinations(PORTS,2)):
                counts = check(ends,spokes)
                print(ends,spokes,*counts,flush=True)
                totals = [a+b for a,b in zip(totals,counts)]
    assert totals == [780,12834]
    print('Cases requiring spoke changes and alternative sets checked:', *totals)
