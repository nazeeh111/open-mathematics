"""Check noncrossing completion and vertex-only polygon strip realization."""

from collections import Counter
from itertools import combinations


def edge(a, b):
    return tuple(sorted((a, b)))


def sides(poly):
    return [edge(a, b) for a, b in zip(poly, poly[1:] + poly[:1])]


def noncrossing_matching(match, rim):
    position = {x: i for i, x in enumerate(rim)}
    if sorted(position[x] for pair in match for x in pair) != list(range(len(rim))):
        return False
    for p, q in combinations(match, 2):
        a, b = sorted(position[x] for x in p)
        x, y = (position[v] for v in q)
        if (a < x < b) != (a < y < b):
            return False
    return True


def adjacent_pair(match, rim):
    for i, a in enumerate(rim):
        b = rim[(i + 1) % len(rim)]
        if edge(a, b) in match:
            return a, b, rim[i - 1]
    raise ValueError("noncrossing matching has no adjacent pair")


def complement(match, rim):
    """Join all exterior paths into one cycle using a second noncrossing pairing."""
    if len(match) == 1:
        return match.copy()
    a, b, predecessor = adjacent_pair(match, rim)
    rest = [x for x in rim if x not in (a, b)]
    answer = complement(match - {edge(a, b)}, rest)
    (old,) = [p for p in answer if predecessor in p]
    (y,) = set(old) - {predecessor}
    return (answer - {old}) | {edge(predecessor, a), edge(b, y)}


def strip(poly, entry, exit_side):
    """Clip ears to traverse all triangles between two specified polygon sides."""
    if len(poly) == 3:
        return [tuple(sorted(poly))]
    for vertex in entry:
        i = poly.index(vertex)
        left, right = poly[i - 1], poly[(i + 1) % len(poly)]
        if exit_side not in (edge(left, vertex), edge(vertex, right)):
            remainder = [x for x in poly if x != vertex]
            return [tuple(sorted((left, vertex, right)))] + strip(
                remainder, edge(left, right), exit_side
            )
    raise ValueError("no ear at either endpoint of entry")


def realize(poly, match):
    """Map each pair of marked rim sides to its own edge-adjacent triangle path."""
    if len(match) == 1:
        (pair,) = match
        return {pair: strip(poly, *pair)}
    boundary = sides(poly)
    selected = {e for pair in match for e in pair}
    a, b, _ = adjacent_pair(match, [e for e in boundary if e in selected])
    begin = boundary.index(a)
    rotated = poly[begin:] + poly[:begin]
    stop = sides(rotated).index(b)
    pocket = rotated[: stop + 2]
    remainder = [rotated[0], *rotated[stop + 1 :]]
    paths = realize(remainder, match - {edge(a, b)})
    paths[edge(a, b)] = strip(pocket, a, b)
    return paths


def matchings(seq):
    if not seq:
        yield set()
        return
    for split in range(1, len(seq), 2):
        for inside in matchings(seq[1:split]):
            for outside in matchings(seq[split + 1 :]):
                yield {edge(seq[0], seq[split])} | inside | outside


def verify(poly, selected, exterior):
    completion = complement(exterior, selected)
    assert noncrossing_matching(completion, selected)
    reached = {selected[0]}
    component = [selected[0]]
    while component:
        current = component.pop()
        for pair in exterior | completion:
            if current in pair:
                for v in set(pair) - reached:
                    reached.add(v)
                    component.append(v)
    assert len(reached) == len(selected)
    paths = realize(poly, completion)
    all_triangles = [f for path in paths.values() for f in path]
    assert len(set(all_triangles)) == len(all_triangles) == len(poly) - 2
    incidence = Counter(e for f in all_triangles for e in combinations(f, 2))
    assert {e for e, multiplicity in incidence.items() if multiplicity == 1} == set(
        sides(poly)
    )
    assert all(n in (1, 2) for n in incidence.values())
    for (a, b), path in paths.items():
        assert (set(a) <= set(path[0]) and set(b) <= set(path[-1])) or (
            set(b) <= set(path[0]) and set(a) <= set(path[-1])
        )
        assert all(len(set(f) & set(g)) == 2 for f, g in zip(path, path[1:]))


if __name__ == "__main__":
    count = 0
    for m in range(3, 11):
        poly = list(range(m))
        for n in range(2, m + 1, 2):
            for selected in combinations(sides(poly), n):
                for arrangement in matchings(selected):
                    verify(poly, selected, arrangement)
                    count += 1
    print(f"{count} marked polygon/matching cases passed, for 3 through 10 corners.")
