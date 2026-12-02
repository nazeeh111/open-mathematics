"""Four-port states for ordinary window trees and one three-axis star."""
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

ports = run_path(str(Path(__file__).with_name("tree-ports.py")))
states = ports["STATES"]
series = ports["series"]
ring = ports["ring"]
column = ports["EMPTY"]


def transpose(signature):
    return frozenset(ports["transpose"](code) for code in signature)


def reflections(signature):
    images = set()
    for perm in ((0,1,2,3), (2,3,0,1), (1,0,3,2), (3,2,1,0)):
        def map_code(code):
            pairs = [tuple(sorted((perm[a], perm[b]))) for a,b in states[code]]
            return states.index(tuple(sorted(pairs)))
        images.add(frozenset(map(map_code, signature)))
    return images


def window(signature):
    return transpose(series(transpose(signature), column))


def terminal_state(edges, outside):
    graph = {}
    for a,b in edges:
        graph.setdefault(a, []).append(b)
        graph.setdefault(b, []).append(a)
    if any(len(neighbors) != (1 if v in outside else 2) for v, neighbors in graph.items()):
        return None
    left = set(graph)
    pairs = []
    while left:
        todo = [left.pop()]
        component = set(todo)
        while todo:
            more = left.intersection(graph[todo.pop()])
            left -= more
            component.update(more)
            todo.extend(more)
        ends = component.intersection(outside)
        if len(ends) != 2:
            return None
        pairs.append(tuple(sorted(outside.index(e) for e in ends)))
    return states.index(tuple(sorted(pairs)))


def local_table():
    # Two complementary child arcs, then triangles abc, abx, bcy, acz.
    contacts = [("px","py","bx","by"), ("py","pz","cy","cz"),
                ("ab","bc","ac"), ("ab","ax","bx"),
                ("bc","by","cy"), ("ac","az","cz")]
    outside = ("px", "pz", "ax", "az")
    node_choices = [(pair,) for pair in combinations(range(3), 2)]
    table = {}
    for a,b in product(range(len(states)), repeat=2):
        outputs = set()
        for four in product(node_choices, repeat=4):
            choices = (states[a], states[b], *four)
            edges = [(labels[i],labels[j]) for labels, code in zip(contacts, choices)
                     for i,j in code]
            result = terminal_state(edges, outside)
            if result is not None:
                outputs.add(result)
        table[a,b] = outputs
    return table


def verify_separated(table):
    """A complementary arc is a positive run followed by zero or more event/run pairs."""
    two = series(column, column)
    long_gaps = {two, series(two, column)}
    gaps = long_gaps | {column}
    arcs, pinch_arcs = set(gaps), set(long_gaps)
    while True:
        events = {window(a) for a in arcs} | {transpose(a) for a in pinch_arcs}
        for a,b in product(arcs, repeat=2):
            events.add(frozenset().union(*(table[i,j] for i,j in product(a,b))))
        events = set().union(*(reflections(a) for a in events))
        prefixes = {series(a,b) for a,b in product(arcs, events)}
        decorated = {series(a,b) for a,b in product(prefixes, gaps)}
        new_arcs = arcs | decorated
        new_pinch_arcs = pinch_arcs | decorated
        if new_arcs == arcs and new_pinch_arcs == pinch_arcs:
            break
        arcs, pinch_arcs = new_arcs, new_pinch_arcs
    assert (len(arcs),len(events)) == (8,16)
    assert all(ring(e,a) for e,a in product(events,arcs))
    print("Unbounded separated trees: 8 arc and 16 event signatures; all 128 closures passed.")


def verify():
    regular = ports["closure"]()[0]
    assert len(regular) == 11 and column in regular
    for a in regular:
        assert reflections(a) <= regular and window(a) in regular
        for b in regular:
            assert series(a,b) in regular and transpose(series(a,b)) in regular

    table = local_table()
    verify_separated(table)
    special = {frozenset().union(*(table[i,j] for i,j in product(a,b)))
               for a,b in product(regular, repeat=2)}
    seed_count = len(special)
    while True:
        grown = set(special)
        for a in special:
            grown.update(reflections(a))
            grown.add(window(a))
            for b in regular:
                for chain in (series(a,b), series(b,a)):
                    grown.update((chain, transpose(chain)))
        if grown == special:
            break
        special = grown
    assert (seed_count, len(special)) == (8, 38)
    assert all(ring(a,b) for a in special for b in regular)
    assert all(ring(a,b) for a in special for b in special)
    print("11 ordinary signatures, 8 initial and 38 closed star signatures;"
          " all 1,862 two-piece closures admit a boundary cycle.")


if __name__ == "__main__":
    verify()
