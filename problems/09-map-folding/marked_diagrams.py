"""Enumerate a bounded-size superset of the rank orders of marked row cells."""
from itertools import combinations_with_replacement, permutations


def triangulations(g):
    """Edge sets of triangulations of a convex polygon in fixed cyclic order."""
    boundary = [(i,i+1) for i in range(g-1)]+[(0,g-1)]
    pending = [([(0,g-1)],[])]
    while pending:
        regions,diagonals = pending.pop()
        if not regions:
            yield boundary+diagonals
            continue
        a,b = regions[-1]
        for c in range(a+1,b):
            pieces = [(u,v) for u,v in ((a,c),(c,b)) if v>u+1]
            pending.append((regions[:-1]+pieces,diagonals+pieces))


def decode_side(k, links):
    """Expand multiplicities of distinct-group chords to ordered boundary ports."""
    g = 2*k
    neighbors = [[] for _ in range(g)]
    for a,b in links:
        neighbors[a].append(b)
        neighbors[b].append(a)
    if any(len(neighbors[a])>1 for a in range(0,g,2)):
        return None
    slots = {}
    for a,targets in enumerate(neighbors):
        targets.sort(key=lambda b:(b-a)%g,reverse=True)
        for j,b in enumerate(targets):
            slots.setdefault((a,b),[]).append((a,j))
    arcs = []
    for a,b in sorted(set(links)):
        arcs.extend(zip(slots[a,b],reversed(slots[b,a])))
    return tuple(map(len,neighbors)),tuple(arcs)


def side_diagrams(k,length):
    """An arc matching in one disk, encoded by endpoint positions within groups."""
    for edges in triangulations(2*k):
        for count in range(length):
            for chosen in combinations_with_replacement(range(len(edges)),count):
                diagram = decode_side(k,[edges[i] for i in chosen])
                if diagram is not None:
                    yield diagram


def trace(k,upper,lower):
    """Recover rank labels in physical order, up to reversal."""
    size,top = upper
    other,bottom = lower
    if size[1::2]!=other[1::2]:
        return None
    ends = []
    for a in range(0,2*k,2):
        degree = size[a]+other[a]
        if degree==1:
            ends.append((a,0))
        elif degree!=2:
            return None
    if len(ends)!=2:
        return None
    graph = {}
    for a,b in top+bottom:
        graph.setdefault(a,[]).append(b)
        graph.setdefault(b,[]).append(a)
    if any(len(v)>2 for v in graph.values()):
        return None
    previous = None
    current = ends[0]
    seen = []
    length = 0
    while current is not None:
        length += 1
        group,_ = current
        if group%2==0:
            seen.append(group//2)
        nxt = next((v for v in graph[current] if v!=previous),None)
        previous,current = current,nxt
    if length!=len(graph) or len(seen)!=k:
        return None
    return tuple(seen)


def diagram_orders(marks,length):
    """Literal chord-code decoder. marks are IDs listed in physical order."""
    marks = tuple(marks)
    k = len(marks)
    if k<2:
        yield marks
        return
    # Enumerating both disks only squares the single-disk bound.
    by_gap = {}
    for diagram in side_diagrams(k,length):
        by_gap.setdefault(diagram[0][1::2],set()).add(diagram)
    for diagrams in by_gap.values():
        for upper in diagrams:
            for lower in diagrams:
                physical = trace(k,upper,lower)
                if physical is not None:
                    for seq in (physical,physical[::-1]):
                        yield tuple(v for _,v in sorted(zip(seq,marks)))


def row_patterns(marks,length):
    """Choose a simpler superset whenever it meets the same counting bound."""
    k = len(marks)
    if k<=8 or k<=(1+length//max(k,1))**4:
        yield from permutations(marks)
        return
    if length<=8*k:
        # Insert one physical end cell. Every intermediate order is itself a
        # valid shorter row, so branches killed here never lose a full order.
        states = [(0,)]
        for i in range(1,length):
            following = []
            for old in states:
                for j in range(i+1):
                    seq = old[:j]+(i,)+old[j:]
                    rank = {v:p for p,v in enumerate(seq)}
                    a,b = sorted((rank[i-1],rank[i]))
                    if all((a<rank[t]<b)==(a<rank[t+1]<b) for t in range((i-1)%2,i-1,2)):
                        following.append(seq)
            states = following
        # This routine is passed IDs with physical columns increasing by one
        # between consecutive IDs in their enclosing row interval.
        start = min(marks)
        selected = set(marks)
        for seq in states:
            yield tuple(start+i for i in seq if start+i in selected)
        return
    yield from diagram_orders(marks,length)
