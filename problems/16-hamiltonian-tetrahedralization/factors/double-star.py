"""Test the boundary of two face-adjacent, three-spoke cells."""
from itertools import product
from pathlib import Path
import runpy

ports = runpy.run_path(str(Path(__file__).with_name('tree-ports.py')))
STATES = ports['STATES']
# Patches use top pole p and lower pole a,b,c,d, respectively.
TERMINALS = [('px','pz','ax','az'), ('py','pw','by','bw'),
             ('px','py','cx','cy'), ('pz','pw','dz','dw')]
FLANKS = [('X','ax','cx','C'), ('Y','by','cy','C'),
          ('Z','az','dz','D'), ('W','bw','dw','D')]


def closes(states):
    adj = {}
    def link(u,v):
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    for row, state in zip(TERMINALS, states):
        for i, j in STATES[state]:
            link(row[i],row[j])
    if any(len(adj.get(a, [])) == 1 for a in ('px','py','pz','pw')):
        return False
    for node, a, b, center in FLANKS:
        for t in (a,b):
            if t in adj:
                link(t,node)
        used = len(adj.get(node, []))
        if used == 0:
            return False
        if used == 1:
            link(node,center)
    center_counts = [len(adj.get(t, [])) for t in ('C','D')]
    if center_counts == [1,1]:
        link('C','D')
    elif center_counts != [2,2]:
        return False
    assert all(len(xs) == 2 for xs in adj.values())
    unseen = set(adj)
    todo = [unseen.pop()]
    while todo:
        for w in adj[todo.pop()]:
            if w in unseen:
                unseen.remove(w)
                todo.append(w)
    return not unseen


def window(signature):
    """Extend a child patch by the two true facets of an adjacent-axis window."""
    output = set()
    for state, left, right, middle in product(signature, (0,1), (0,1), (0,1)):
        paths = [list(pair) for pair in STATES[state]]
        used = {v for pair in paths for v in pair}
        if (2 in used) + left + middle != 2 or (3 in used) + right + middle != 2:
            continue
        if left:
            paths.append([2,6])
        if right:
            paths.append([3,7])
        if middle:
            paths.append([2,3])
        pairs = []
        while paths:
            component = set(paths.pop())
            while (touching := next((p for p in paths if component.intersection(p)), None)):
                paths.remove(touching)
                component.update(touching)
            outer = (0,1,6,7)
            ends = tuple(i for i,v in enumerate(outer) if v in component)
            if len(ends) != 2:
                break
            pairs.append(ends)
        else:
            output.add(STATES.index(tuple(sorted(pairs))))
    return frozenset(output)


def reflect(signature, permutation):
    return frozenset(STATES.index(tuple(sorted(
        tuple(sorted((permutation[a],permutation[b]))) for a,b in STATES[state])))
        for state in signature)


def main():
    sigs = sorted(ports['closure']()[1], key=lambda s: (len(s),sorted(s)))
    assert len(sigs) == 11
    assert all(window(s) in sigs for s in sigs)
    assert all(reflect(s,p) in sigs for s in sigs for p in ((1,0,3,2),(2,3,0,1)))
    assert all(reflect(ports['series'](a,b), (0,2,1,3)) in sigs for a,b in product(sigs,repeat=2))
    accepting = [states for states in product(range(len(STATES)),repeat=4) if closes(states)]
    outcomes = {}
    for choices in product(sigs, repeat=4):
        ok = any(all(s in patch for s,patch in zip(states,choices)) for states in accepting)
        outcomes[choices] = ok
    failures = [t for t,ok in outcomes.items() if not ok]
    print(len(accepting),'closed state tuples;',len(outcomes)-len(failures),'of',len(outcomes),'signature tuples pass')
    assert len(accepting) == 126 and not failures
    print('11 window transforms, 22 row/column reversals and 121 transposed series joins passed.')


if __name__ == '__main__':
    main()
