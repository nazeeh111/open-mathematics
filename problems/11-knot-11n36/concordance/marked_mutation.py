"""Test diagram-visible mutations on two band presentations of Conway."""

from itertools import combinations

import snappy
from spherogram import Link
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels
from spherogram.links.links_base import Crossing


def adjacency(link):
    return {(c.label, i): (n.label, j)
            for c in link.crossings for i, (n, j) in enumerate(c.adjacent)}


def connected(crossings, adjacent):
    seen = {min(crossings)}
    pending = list(seen)
    while pending:
        crossing = pending.pop()
        for index in range(4):
            neighbor, _ = adjacent[crossing, index]
            if neighbor in crossings and neighbor not in seen:
                seen.add(neighbor)
                pending.append(neighbor)
    return seen == crossings


def boundary_cycle(first, inside, adjacent):
    port = first
    boundary = []
    seen = set()
    while port not in seen:
        seen.add(port)
        crossing, index = port
        port = crossing, (index + 1) % 4
        if adjacent[port][0] in inside:
            port = adjacent[port]
        else:
            boundary.append(port)
    return boundary


def four_ended_cuts(link):
    adjacent = adjacency(link)
    labels = set(c.label for c in link.crossings)
    first = min(labels)
    for size in range(1, len(labels) - 2):
        for remainder in combinations(sorted(labels - {first}), size):
            inside = {first, *remainder}
            outside = labels - inside
            cut = {p for p, q in adjacent.items() if p[0] in inside and q[0] in outside}
            if len(cut) != 4 or not (connected(inside, adjacent) and connected(outside, adjacent)):
                continue
            boundary = boundary_cycle(min(cut), inside, adjacent)
            if len(boundary) == 4 and set(boundary) == cut:
                yield inside, boundary


def mutate(link, inside, boundary, rotation):
    adjacent = adjacency(link)
    outside = [adjacent[port] for port in boundary]
    permutation = ((2, 3, 0, 1), (1, 0, 3, 2), (3, 2, 1, 0))[rotation]
    reattach = dict(zip(boundary, (outside[i] for i in permutation)))
    crossings = {c.label: Crossing(c.label) for c in link.crossings}

    def transform(port):
        crossing, index = port
        # An axis in the projection plane reflects the drawing and switches depth.
        if rotation and crossing in inside:
            index = (1 - index) % 4
        return crossings[crossing], index

    for port, other in adjacent.items():
        if port not in outside:
            crossing, index = transform(port)
            crossing[index] = transform(reattach.get(port, other))
    return Link(list(crossings.values()))


def same_knot(link, reference):
    if len(link.link_components) != 1:
        return False
    candidate = link.exterior()
    try:
        return any(iso.extends_to_link() for iso in
                   candidate.is_isometric_to(reference, return_isometries=True))
    except RuntimeError:
        return False


def check_band(source, band):
    target = add_one_band(source, band)
    print("Band", band, "target crossings", len(target.crossings))
    assert same_knot(target, Link("11n34").exterior())
    kt = Link("11n42").exterior()
    mutant = Link("11n44").exterior()
    cuts = list(four_ended_cuts(target))
    assert len(cuts) == 6
    hits = []
    for inside, boundary in cuts:
        for rotation in range(3):
            if not same_knot(mutate(target, inside, boundary, rotation), kt):
                continue
            hits.append((inside, boundary, rotation))
            print("Kinoshita–Terasaka target:", sorted(inside), boundary, rotation)

    sphere = {0, 1, 2, 3, 4}
    target_boundary = [(2, 0), (4, 2), (3, 1), (0, 1)]
    assert hits == [(sphere, target_boundary, 0), (sphere, target_boundary, 1)]
    # Band surgery changes the orientation of some crossings. A half-turn of
    # their port labels recovers the corresponding ports on the source circle.
    source_boundary = [(2, 2), (4, 2), (3, 3), (0, 3)]
    source_cut = {p for p, q in adjacency(source).items()
                  if p[0] in sphere and q[0] not in sphere}
    assert set(source_boundary) == source_cut
    assert boundary_cycle(source_boundary[-1], sphere, adjacency(source)) == source_boundary
    # Check that the source and banded diagrams agree on internal tangle edges.
    reversed_ports = {0, 1, 2, 3}

    def align(port):
        crossing, index = port
        return crossing, (index + 2 * (crossing in reversed_ports)) % 4

    assert [align(port) for port in target_boundary] == source_boundary
    source_adjacency = adjacency(source)
    for port, other in adjacency(target).items():
        if port[0] in sphere and other[0] in sphere:
            assert source_adjacency[align(port)] == align(other)

    for _, _, rotation in hits:
        changed_source = mutate(source, sphere, source_boundary, rotation)
        assert same_knot(changed_source, mutant)
        assert not same_knot(changed_source, source.exterior())
    print("Both half-turns give 11n44 on the source side.")


def main():
    print("SnapPy", snappy.__version__)
    source = Link("11n36")
    normalize_crossing_labels(source)
    check_band(source, Band([(6, 1), (10, 0), (10, 1)], [False], -1))
    check_band(source, Band(
        [(6, 1), (6, 2), (6, 3), (9, 0), (9, 1), (4, 2)],
        [True, True, False, False], -1,
    ))


if __name__ == "__main__":
    main()
