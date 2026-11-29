"""Replay knot Floer thinness and the published 11n44 band."""

from collections import Counter
from importlib.metadata import version
import random

from spherogram import Link
from spherogram.links.links_base import Crossing
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels


def diagram_code(link):
    """Canonical signed Gauss word under shifts and reversal."""
    component, = link.link_components
    words = []
    for traversal in (component, component[::-1]):
        for start in range(len(traversal)):
            labels = {}
            words.append(tuple(
                (labels.setdefault(point.crossing, len(labels)),
                 point.strand_index % 2, point.crossing.sign)
                for point in traversal[start:] + traversal[:start]
            ))
    return min(words)


def mutate_11n44(link):
    """Rotate the tangle on crossing labels 0 through 4 in the plane."""
    adjacencies = {
        (k, i): (neighbor.label, j)
        for k, crossing in enumerate(link.crossings)
        for i, (neighbor, j) in enumerate(crossing.adjacent)
    }
    inside_slots = [(0, 3), (2, 2), (4, 2), (3, 3)]
    inside = set(range(5))
    boundary = []
    crossing, index = inside_slots[0]
    while len(boundary) < 4:
        index = (index + 1) % 4
        neighbor, next_index = adjacencies[(crossing, index)]
        if neighbor in inside:
            crossing, index = neighbor, next_index
        else:
            boundary.append((crossing, index))
    assert boundary == inside_slots[1:] + inside_slots[:1]
    outside_slots = [adjacencies[slot] for slot in inside_slots]
    assert outside_slots == [(10, 3), (5, 0), (8, 3), (7, 2)]
    assert len({
        slot for slot, other in adjacencies.items()
        if slot[0] <= 4 < other[0]
    }) == 4
    assert adjacencies[(3, 2)][0] <= 4 < adjacencies[(7, 3)][0]
    mutation = dict(zip(inside_slots, outside_slots[2:] + outside_slots[:2]))
    crossings = [Crossing(k) for k in range(len(link.crossings))]
    for slot, other in adjacencies.items():
        if slot in outside_slots:
            continue
        k, i = slot
        m, j = mutation.get(slot, other)
        crossings[k][i] = (crossings[m], j)
    return Link(crossings)


def main():
    print("spherogram", version("spherogram"))
    print("knot_floer_homology", version("knot_floer_homology"))
    for name in ("11n36", "11n44"):
        link = Link(name)
        for diagram in (link, link.mirror()):
            floer = diagram.knot_floer_homology(complex=True)
            delta = Counter(m - a for a, m in floer["generators"].values())
            print(name, "DT", diagram.DT_code(), "tau", floer["tau"], "M-A", dict(delta))
            assert delta == {-floer["tau"]: 67}
            assert abs(floer["tau"]) == 1

    mutant = Link("11n44")
    normalize_crossing_labels(mutant)
    image = mutate_11n44(mutant)
    assert diagram_code(image) == diagram_code(Link("11n36"))
    print("Mutated PD", image.PD_code())
    ribbon_target = add_one_band(mutant, Band([(3, 2), (7, 3)], [], -1))
    print("Banded PD", ribbon_target.PD_code())
    random.seed(11044)
    ribbon_target.simplify("level", type_III_limit=100)
    print("Simplified PD", ribbon_target.PD_code())
    code = diagram_code(ribbon_target)
    assert code == diagram_code(Link("6_1").mirror())
    print("Published 11n44 band gives the mirror of Spherogram's 6_1.")


if __name__ == "__main__":
    main()
