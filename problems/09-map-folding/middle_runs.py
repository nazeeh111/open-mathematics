"""Decide existence of a fold with a bounded number of middle runs after omissions."""
from itertools import combinations, permutations, product

from band_orders import advance, coord, schedule
from closure import maekawa
from mirror_shell import exact_orders


def transitions(summary,tag,radius,increasing_only):
    """Keep a new middle cell in one rank slot or skip it."""
    slots,current,direction = summary
    key = coord(tag,0)
    def old(mark):
        previous,age = mark
        return coord(previous,-age)
    def advance_age(mark):
        previous,age = mark
        return previous,min(radius+1,age+1)
    aged = tuple(None if s is None else tuple(map(advance_age,s)) for s in slots)
    yield (aged,current,direction),1
    marker = tag,1
    for j,slot in enumerate(slots):
        if slot is not None and current!=j:
            continue
        if any(s is not None and old(s[1])>=key for s in slots[:j]):
            continue
        if any(s is not None and old(s[0])<=key for s in slots[j+1:]):
            continue
        if slot is None:
            directions = (1,) if increasing_only else (1,-1)
            bounds = marker,marker
        elif direction==1 and old(slot[1])<key:
            directions = (1,)
            bounds = aged[j][0],marker
        elif direction==-1 and key<old(slot[0]):
            directions = (-1,)
            bounds = marker,aged[j][1]
        else:
            continue
        for d in directions:
            yield (aged[:j]+(bounds,)+aged[j+1:],j,d),0


def bounded_search(n,labels,bands,radius,runs,k,increasing_only=False):
    """Finite-state band and slot search, minimizing omissions at each state."""
    alphabet = tuple(product(range(bands),range(radius+1),range(3*(radius+1))))
    empty = (None,)*runs,-1,0
    states = {(((),frozenset()),empty):0}
    for edges in schedule(n,labels):
        following = {}
        for tags in permutations(alphabet,3):
            for (geometry,summary),cost in states.items():
                new = advance(geometry,tags,edges,radius)
                if new is None:
                    continue
                for updated,extra in transitions(summary,tags[1],radius,increasing_only):
                    candidate = cost+extra
                    key = new,updated
                    if candidate<=k and candidate<following.get(key,k+1):
                        following[key] = candidate
        states = following
        if not states:
            return False
    return bool(states)


def within_budget(middle,runs,k,increasing_only=False):
    for chosen in combinations(range(len(middle)),len(middle)-k):
        relabel = {v:i for i,v in enumerate(chosen)}
        perm = [relabel[v] for v in middle if v in relabel]
        jumps = [b-a for a,b in zip(perm,perm[1:])]
        count = bool(perm)+sum((d!=1 if increasing_only else abs(d)!=1) for d in jumps)
        if count<=runs:
            return True
    return False


def centers(n,labels):
    seams = [[0]*n for _ in range(2)]
    for j,column in enumerate(schedule(n,labels)):
        for (a,_),(b,_),page in column:
            if page>=2:
                seams[min(a,b)][j] = int(a<b)
    return sum(any(s[i-1]==s[i]==s[i+1] for s in seams) for i in range(1,n-1))


def exists(n,labels,runs,k,increasing_only=False):
    """Existence of a fold whose retained middle permutation has at most runs pieces."""
    t = centers(n,labels)
    if not 0<=k<=n or not 1<=runs<=n:
        raise ValueError("expected a positive run bound and valid omission budget")
    if not maekawa(n,labels):
        return False
    if n<=8:
        for rank in exact_orders(n,labels):
            middle = sorted(range(n),key=lambda j:rank[n+j])
            if within_budget(middle,runs,k,increasing_only):
                return True
        return False
    regions = 2*(runs+k)+1
    exceptions = k+14*(k+2*runs+t+2)
    return bounded_search(n,labels,2*(9*regions+2*exceptions),6,runs,k,increasing_only)


def middle_ancestors(bridges,relations):
    """Count middle sources reaching each middle cell, including itself."""
    n = len(relations)
    masks = [[sum(1<<b for a,b in relation if a==r) for r in range(3)]
             for relation in relations]
    answer = [1]*n
    for step in (1,-1):
        counts = [0]*8
        for j in (range(n) if step==1 else reversed(range(n))):
            answer[j] += sum(counts[m] for m in (2,3,6,7))
            counts[masks[j][1]] += 1
            dest = j+step
            if not 0<=dest<n:
                break
            forward = [0]*3
            for a,b in bridges[min(j,dest)]:
                if (b-a)*step>0:
                    forward[a%3] = masks[dest][b%3]
            updated = [0]*8
            for mask,count in enumerate(counts):
                new = 0
                for i in range(3):
                    if mask>>i&1:
                        new |= forward[i]
                if new:
                    updated[new] += count
            counts = updated
    return answer


def possibly_split(n,labels):
    """Count middle hinges splittable by another middle cell in a topological order."""
    from damaged_spine import separator_relations
    info = separator_relations(n,labels)
    if info is None:
        return None
    bridges,relations = info
    ancestors = middle_ancestors(bridges,relations)
    transpose = lambda tables: [[(b,a) for a,b in edges] for edges in tables]
    descendants = middle_ancestors(transpose(bridges),transpose(relations))
    count = 0
    for j,edges in enumerate(bridges):
        lower,upper = (j,j+1) if (1,4) in edges else (j+1,j)
        count += ancestors[lower]+descendants[upper]<n
    return count


def solve(n,labels):
    """Unrestricted MV-only decision with an input-derived run bound."""
    schedule(n,labels)
    if not maekawa(n,labels):
        return False
    u = possibly_split(n,labels)
    if u is None:
        return False
    if n<=16:
        return next(exact_orders(n,labels),None) is not None
    # Every fold meets the run bound, so no slot monitor is needed here.
    from band_orders import recognize
    r = u+1
    t = centers(n,labels)
    return recognize(n,labels,2*(9*(2*r+1)+28*(2*r+t+2)),6)
