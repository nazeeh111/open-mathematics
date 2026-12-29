"""Choose disjoint fan joins under arbitrary local pair choices.

An edge is a set of current component labels. Edges are retained by index.
The callers are responsible for the geometric hypotheses and obtaining
the chosen pair from their current meshes. Run this file to self-test.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement


def matched(supports, omitted):
    """Can every index choose a distinct cycle outside omitted?"""
    assigned = {}

    def place(index, seen):
        for v in sorted(supports[index] - omitted):
            if v in seen:
                continue
            seen.add(v)
            if v not in assigned or place(assigned[v], seen):
                assigned[v] = index
                return True
        return False

    return all(place(i, set()) for i in supports)


def test(supports, removals):
    vertices = set().union(*supports.values())
    if not supports:
        return True
    if len(vertices) <= removals:
        return False
    return all(matched(supports, set(subset))
               for subset in combinations(vertices, removals))


def retain(edges):
    """Indices of a maximal family satisfying the strict Hall inequalities."""
    selected = {}
    for i, edge in enumerate(edges):
        enlarged = {**selected, i:frozenset(edge)}
        if test(enlarged, 1):
            selected = enlarged
    return selected


def next_fan(selected):
    """Return a safe fan index before the geometric operation picks a pair."""
    assert selected and test(selected, 1)
    if test(selected, 2):
        return min(selected)
    minimal = selected.copy()
    for i in list(selected):
        smaller = minimal.copy()
        del smaller[i]
        if not test(smaller, 2):
            minimal = smaller
    return min(minimal)


def contract(selected, index, u, v):
    assert u != v and {u,v} <= selected[index]
    return {i:frozenset(u if x == v else x for x in edge)
            for i, edge in selected.items() if i != index}


def partitions(vertices):
    if not vertices:
        yield []
        return
    u = vertices[0]
    for blocks in partitions(vertices[1:]):
        yield [{u}] + blocks
        for i in range(len(blocks)):
            yield blocks[:i] + [blocks[i]|{u}] + blocks[i+1:]


def rank(n, edges):
    def crossed(blocks):
        return sum(not any(e <= b for b in blocks) for e in edges)
    return min(n - len(p) + crossed(p) for p in partitions(list(range(n))))


@cache
def adversary(entries):
    """Try every pair for the selected fan, then all choices thereafter."""
    if not entries:
        return 1
    selected = dict(entries)
    i = next_fan(selected)
    return sum(adversary(tuple(contract(selected,i,u,v).items()))
               for u,v in combinations(selected[i],2))


def main():
    for n in range(2,5):
        available = [frozenset(p) for k in range(2,n+1)
                     for p in combinations(range(n),k)]
        families = leaves = 0
        for size in range(1,5):
            for edges in combinations_with_replacement(available, size):
                chosen = retain(edges)
                assert len(chosen) == rank(n, edges)
                leaves += adversary(tuple(chosen.items()))
                families += 1
        print(n, 'cycles, families', families, 'complete choice sequences', leaves)
    sample = [{0,1,2},{0,1,2},{1,2,3,4},{3,4,5},{3,4,5},{2,4,6}]
    chosen = retain(sample)
    assert len(chosen) == rank(7, sample) == 6
    print('Seven-cycle example, choices', adversary(tuple(chosen.items())))


if __name__ == '__main__':
    main()
