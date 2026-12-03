"""Check a full background and a compatible puncture on Petersen and Heawood covers.

Each row (p,a,b) specifies the desired cap color p and two forbidden flank
colors a,b. Cap colors can repeat after splitting the root into three leaves.
"""
from itertools import combinations, combinations_with_replacement, permutations

from heawood_pole import EDGES as HEAWOOD
from petersen_pole import EDGES as PETERSEN
from pilot import accepts_constraints, named_constraints

COLORS = range(6)
CAPS = (0,3,6)


def boundary_orbits():
    """Sort ports and flank pairs, then quotient by all six-color permutations."""
    rows = sorted((p,a,b) for p in COLORS for a,b in combinations(COLORS,2) if p not in (a,b))
    remaining = set(combinations_with_replacement(rows,3))
    assert len(remaining)==37820
    representatives = []
    for boundary in sorted(remaining):
        if boundary not in remaining:
            continue
        representatives.append(boundary)
        for perm in permutations(COLORS):
            image = tuple(sorted((perm[p],*sorted((perm[a],perm[b]))) for p,a,b in boundary))
            remaining.discard(image)
    assert not remaining and len(representatives)==89
    return representatives


def constraints_by_last_edge(edges):
    """Encode each forbidden assignment by one or two required inequalities."""
    rules = [[] for _ in edges]
    incident,windows = named_constraints(edges)
    for i,j in incident:
        rules[max(i,j)].append(((i,j),))
    for a,b in windows:
        rules[max(*a,*b)].append((a,b))
    return rules


def solve(edges,boundary):
    """All non-cap positions must share the same value in the two colorings."""
    # Fix both root triples first; assign paired arm and then interior colors.
    order = list(CAPS) + [i for i in range(len(edges)) if i not in CAPS]
    opened = [edges[i] for i in order]
    root = max(v for edge in edges for v in edge)+1
    closed = [(u,root if j<3 else v) for j,(u,v) in enumerate(opened)]
    open_rules,closed_rules = map(constraints_by_last_edge,(opened,closed))
    new = [row[0] for row in boundary]
    choices = [sorted(set(COLORS)-set(row)) for row in boundary for _ in range(2)]
    choices += [list(COLORS)]*(len(edges)-9)
    old = []
    def search():
        j = len(new)
        if j==len(edges):
            return True
        for c in choices[j-3]:
            new.append(c)
            old.append(c)
            if (all(any(new[a]!=new[b] for a,b in rule) for rule in open_rules[j])
                and all(any(old[a]!=old[b] for a,b in rule) for rule in closed_rules[j])
                and search()):
                return True
            new.pop()
            old.pop()
        return False
    trials = sorted(permutations(COLORS,3), key=lambda q:sum(a!=b for a,b in zip(q,new)))
    for q in trials:
        old[:] = q
        if search():
            return tuple(new[order.index(i)] for i in range(len(edges))),q
    raise AssertionError(f'no compatible background and reset for {boundary}')


def verify(edges,boundary,word,q,opened,closed):
    full = list(word)
    for j,i in enumerate(CAPS):
        p,a,b = boundary[j]
        assert word[i]==p and {a,b}.isdisjoint(word[i+1:i+3])
        full[i] = q[j]
    assert all(0<=c<6 for c in (*word,*q))
    assert accepts_constraints(opened,word)
    assert accepts_constraints(closed,full)


def replay():
    boundaries = boundary_orbits()
    for name,edges in [('Petersen',PETERSEN),('Heawood',HEAWOOD)]:
        root = max(v for edge in edges for v in edge)+1
        full = [(u,root if i in CAPS else v) for i,(u,v) in enumerate(edges)]
        opened,closed = map(named_constraints,(edges,full))
        for b in boundaries:
            word,q = solve(edges,b)
            verify(edges,b,word,q,opened,closed)
        chord = '012034034025145' if name=='Petersen' else '012034034230141021253'
        word = tuple(map(int,chord))
        verify(edges,((0,3,4),(0,1,2),(0,1,2)),word,(0,1,2),opened,closed)
        assert set(word[1:3]).isdisjoint(word[4:6])
        print(name, len(boundaries),'boundary orbits have compatible full and opened colorings')


if __name__=='__main__':
    replay()
