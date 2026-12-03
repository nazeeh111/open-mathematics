"""Check the two-facet joining step by exhaustive noncrossing local pairings."""
from itertools import product
from pathlib import Path
from runpy import run_path

matching = run_path(str(Path(__file__).resolve().parents[1] /
                        'specialization' / 'single_polygon_cycle.py'))['matchings']


def connected(links, nodes):
    # Links with both ends equal as pairs in two matchings count twice.
    stack = [nodes[0]]
    seen = set(stack)
    while stack:
        v = stack.pop()
        for a,b in links:
            if a == v or b == v:
                w = b if v == a else a
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
    return set(nodes) == seen


def works(n, split, external):
    left = list(range(split))
    right = list(range(split, n))
    crossing = sum(a < split <= b for a,b in external)
    if not crossing:
        # Make a separate circuit on each active face, then open at the hinge.
        for rim in (left, right):
            if rim:
                local = [(a,b) for a,b in external if a in rim]
                if not any(connected(local + list(m), rim) for m in matching(rim)):
                    return False
        return True
    edges = list(external)
    if crossing % 2:
        left.append(n)
        right.append(n+1)
        edges.append((n,n+1))
    return any(connected(edges + list(a) + list(b), left+right)
               for a,b in product(matching(left), matching(right)))


if __name__ == '__main__':
    checked = 0
    for n in range(2, 13, 2):
        for external in matching(list(range(n))):
            for split in range(n+1):
                assert works(n, split, external), (n, split, external)
                checked += 1
    print(f'{checked} exterior pairings and placements of the hinge verified')
