"""Five-cycles remaining after two steps in an assembled binary tree.

Run python3 -B leafcycles.py alongside branching.py. We use the block
triangles and the two rims defined there. No realization data are needed.
"""

from itertools import combinations, pairwise

from branching import APEX, FORK, LEAF, OPEN, OUT, B, P, block, g, r


def edges(triangles):
    return {frozenset(e) for t in triangles for e in combinations(t, 2)}


def cycle(order):
    return {frozenset(e) for e in pairwise((*order, order[0]))}


def ball(graph, center):
    """Closed neighborhood of radius two in an undirected edge set."""
    reached = {center}
    for _ in range(2):
        reached |= set().union(*(e for e in graph if e & reached))
    return reached


def separation():
    assert OPEN == (B, r(1), g(0), g(7), r(7))
    assert set(OUT[0]) & set(OUT[1]) == {P}
    assert all(set(OPEN).isdisjoint(rim) for rim in OUT)
    leaf = edges(LEAF)
    private = set().union(*leaf) - set(OPEN)
    assert cycle(OPEN) == {e for e in leaf if e <= set(OPEN)}
    # An exterior center sees at most two consecutive entrance sites.
    # A private site is then within two steps only via one of these.
    options = [set(), *({v} for v in OPEN), *cycle(OPEN)]
    assert len(options) == 11
    for neighbors in options:
        if B in neighbors:
            order = g(2), g(3), g(4), g(5), P
        else:
            order = g(2), g(3), g(4), r(4), r(3)
        sites = set(order)
        assert len(sites) == 5 and sites <= private
        assert cycle(order) <= leaf
        assert not any(e & neighbors and e & sites for e in leaf)
    print(
        "Private five-cycles survive all", len(options), "possible rim-neighbor sets."
    )


def small_heights():
    # At height zero the only site beyond two steps from the pole is b.
    sphere = tuple(block())
    all_edges = edges(sphere)
    assert set().union(*all_edges) - ball(all_edges, P) == {B}
    # At height one restore the root cap but remove both child stars.
    cap = tuple(t for t in sphere if APEX in t)
    root = edges((*FORK, *cap))
    assert set().union(*root) - ball(root, P) == {B}
    assert all(P in rim and B not in rim for rim in OUT)
    # In either child the root pole is an arbitrary entrance vertex.
    # Restrict to private sites after the two steps within that leaf.
    leaf = edges(LEAF)
    private = set().union(*leaf) - set(OPEN)
    paths = [
        (P,),
        tuple(g(i) for i in range(3, 7)),
        tuple(r(i) for i in range(3, 7)),
        tuple(r(i) for i in range(2, 6)),
        tuple(g(i) for i in range(1, 5)),
    ]
    assert len(paths) == len(OPEN)
    for center, order in zip(OPEN, paths):
        survivors = private - ball(leaf, center)
        assert survivors == set(order)
        assert {e for e in leaf if e <= survivors} == {
            frozenset(e) for e in pairwise(order)
        }
    print("Both root tests and all five private paths passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    separation()
    small_heights()
