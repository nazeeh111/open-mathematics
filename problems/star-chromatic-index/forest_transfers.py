"""Strong six-coloring of a forest with an independently decorated cut at each leaf."""
from itertools import combinations, permutations, product
from functools import lru_cache
from spare_surgery import schedule

NAMES = frozenset(range(6))


@lru_cache(maxsize=None)
def acceptable(blank, arms, spoke, forbidden):
    return len(schedule(blank, arms, spoke, forbidden)) <= 3


def children(blank, preceding, incoming, decorations):
    for choices in permutations(sorted(NAMES - preceding), len(decorations)):
        palette = frozenset(choices) | incoming
        if all(a is None or acceptable(blank, a, c, palette-{c})
               for c,a in zip(choices,decorations)):
            return choices
    raise AssertionError("No compatible strong child colors")


def color_cut(edges, inside, arms, blank):
    adj = {}
    for e,(u,v) in enumerate(edges):
        adj.setdefault(u, []).append((v,e))
        adj.setdefault(v, []).append((u,e))
    colors = [None]*len(edges)
    seen = set()
    for root in sorted(inside):
        if root in seen:
            continue
        seen.add(root)
        queue = [(root,None,frozenset())]
        for u, prev, preceding in queue:
            row = [(v,e) for v,e in adj.get(u,[]) if e!=prev]
            incoming = frozenset() if prev is None else frozenset([colors[prev]])
            choices = children(blank, preceding, incoming, [arms.get(v) for v,e in row])
            palette = incoming | frozenset(choices)
            for (v,e), c in zip(row,choices):
                if v in seen:
                    raise ValueError("Forest contains a cycle or repeated cut endpoint")
                seen.add(v)
                colors[e] = c
                if v in inside:
                    queue.append((v,e,palette))
    return colors


def replay():
    pairs = [frozenset(a) for a in combinations(range(5),2)]
    for a in product(pairs, repeat=3):
        children(5,frozenset(),frozenset(),a)
    for triple in combinations(range(6),3):
        for c in triple:
            for a in product(pairs,repeat=2):
                children(5,frozenset(triple),frozenset([c]),a)
    print('1,000 root and 6,000 nonroot decorations verified')


if __name__ == '__main__':
    replay()
