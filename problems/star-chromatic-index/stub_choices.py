"""A connected exterior testing the reduction to a two-edge path with a leaf."""
from itertools import product
from pilot import accepts_constraints, direct_accepts, named_constraints

rows = [
    (0,2,2), (2,4,4), (4,5,2),
    (0,6,3), (6,7,1), (6,8,5), (8,9,3),
    (1,10,4), (10,11,0),
    (1,14,5), (14,15,2), (15,16,5), (14,17,3), (17,18,5),
    (2,10,1),
]
edges = [(u,v) for u,v,_ in rows]
colors = [c for _,_,c in rows]


def profile(x):
    allowed = {}
    for p in range(6):
        if not direct_accepts(edges + [(x,19)], colors + [p]):
            continue
        active = set()
        for u,v,t in rows:
            if x not in (u,v):
                continue
            other = u if x == v else v
            if any(other in (a,b) and c == p for a,b,c in rows):
                active.add(t)
        allowed[p] = active
    return allowed


if __name__ == '__main__':
    assert profile(0) == {0: set(), 1: {2,3}}
    assert profile(1) == {0: {4}}
    assert direct_accepts(edges + [(0,19),(19,1),(19,20)], colors + [1,0,5])
    doubled = edges + [(0,19),(19,20),(19,20),(20,1)]
    constraints = named_constraints(doubled)
    assert not any(accepts_constraints(constraints, colors + list(word))
                   for word in product(range(6), repeat=4))
    recolored = colors.copy()
    recolored[0] = 0
    assert direct_accepts(doubled, recolored + [2,1,3,0])
    print("Path with pendant accepted. All 1296 fixed-boundary extensions rejected.")
    print("Changing edge (0,2) from 2 to 0 gives a verified global six-coloring.")
