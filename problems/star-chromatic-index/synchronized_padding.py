"""Exact boundary synchronization for two colored binary trees."""
from itertools import combinations, permutations, product

COLORS = frozenset(range(6))


def children(state):
    palette, incoming = state
    for x,y in permutations(sorted(COLORS-palette),2):
        new = frozenset((incoming,x,y))
        yield (new,x),(new,y)


def replay():
    states = [(frozenset(p),c) for p in combinations(COLORS,3) for c in p]
    children_of = {s:list(children(s)) for s in states}
    reachable = {(s,s) for s in states}
    sizes = [len(reachable)]
    for _ in range(3):
        reachable = {(s,t) for s,t in product(states,repeat=2)
                     if any((a,x) in reachable and (b,y) in reachable
                            for a,b in children_of[s] for x,y in children_of[t])}
        sizes.append(len(reachable))
    assert sizes == [60,420,1800,3600]
    print('ordered pairs of leaf states synchronizing by depth:',sizes)


if __name__=='__main__':
    replay()
