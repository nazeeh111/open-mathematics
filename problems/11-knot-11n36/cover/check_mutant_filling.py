"""Replay the diagram, ribbon bands and linking form for the mutant filling.

Requires SnapPy 3.3.2 and Spherogram 2.4.1. All matrix arithmetic is exact.
"""

from collections import defaultdict
from fractions import Fraction
from math import prod

from snappy import Link
from spherogram.links.bands.core import Band, add_one_band, dual_graph, normalize_crossing_labels
from spherogram.links.links_base import CrossingStrand
from spherogram.links.simplify import (
    possible_type_III_moves,
    reidemeister_I_and_II,
    reidemeister_III,
)

# SnapPy's crossing order and port convention, with zero-based arc labels.
PD_36 = [
    (2, 0, 3, 21), (0, 6, 1, 5), (6, 2, 7, 1), (3, 11, 4, 10),
    (11, 5, 12, 4), (7, 15, 8, 14), (19, 8, 20, 9), (9, 16, 10, 17),
    (17, 12, 18, 13), (13, 18, 14, 19), (15, 21, 16, 20),
]
PD_44 = [
    (2, 0, 3, 21), (0, 6, 1, 5), (6, 2, 7, 1), (3, 11, 4, 10),
    (11, 5, 12, 4), (7, 16, 8, 17), (13, 8, 14, 9), (9, 19, 10, 18),
    (17, 13, 18, 12), (19, 14, 20, 15), (15, 20, 16, 21),
]
PD_STEVEDORE = [
    (5, 2, 6, 3), (1, 6, 2, 7), (11, 8, 0, 9),
    (3, 11, 4, 10), (9, 5, 10, 4), (7, 0, 8, 1),
]

# Type III records three face ports. Types I and II record removed crossings,
# with the first label being the crossing at which the move is checked.
TO_STEVEDORE = [
    ((3, 3), (11, 2), (4, 3)), (3, 8), (4, 7), (6,),
    ((0, 3), (11, 2), (1, 1)), ((11, 3), (0, 2), (2, 3)), (0,),
]
TO_UNLINK = [
    ((0, 0), (3, 2), (6, 1)), (1, 3),
    ((2, 1), (0, 0), (4, 3)), (2, 6), (0,), (4, 5),
]

SEIFERT_36 = [
    [-1, 0, 0, 0, 0, 0, 0, 0],
    [-1, -1, 0, 0, 0, 0, 0, 0],
    [-1, -1, -1, 0, 0, 0, -1, 0],
    [0, 0, -1, 1, 0, 1, -1, 1],
    [0, 0, -1, 0, -1, 0, -1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [-1, -1, 0, 0, 0, 0, -1, 0],
    [0, 0, -1, 0, 0, 1, 0, 1],
]


def edge_mates(diagram):
    occurrences = defaultdict(list)
    for crossing, ports in enumerate(diagram):
        for port, arc in enumerate(ports):
            occurrences[arc].append((crossing, port))
    mates = {}
    for first, second in occurrences.values():
        mates[first] = second
        mates[second] = first
    return mates


def check_mutation():
    mates_36 = edge_mates(PD_36)
    mates_44 = edge_mates(PD_44)
    inside_crossings = dict(enumerate([7, 6, 5, 10, 9, 8], start=5))
    for mates in (mates_36, mates_44):
        for subset in (set(inside_crossings), set(range(5))):
            pending = [min(subset)]
            reached = set(pending)
            while pending:
                crossing = pending.pop()
                for port in range(4):
                    neighbor = mates[crossing, port][0]
                    if neighbor in subset - reached:
                        reached.add(neighbor)
                        pending.append(neighbor)
            assert reached == subset

    def rotate(endpoint):
        crossing, port = endpoint
        if crossing in inside_crossings:
            return inside_crossings[crossing], (port + 2) % 4
        return endpoint

    # Check each internal arc and record the permutation at the four cut arcs.
    boundary = {}
    for endpoint, mate in mates_36.items():
        endpoint_inside = endpoint[0] in inside_crossings
        mate_inside = mate[0] in inside_crossings
        if endpoint_inside == mate_inside:
            assert mates_44[rotate(endpoint)] == rotate(mate)
        elif not endpoint_inside:
            boundary[endpoint] = mates_44[rotate(mate)]

    assert boundary == {
        (0, 3): (4, 2), (4, 2): (0, 3),
        (2, 2): (3, 3), (3, 3): (2, 2),
    }
    print("Conway mutation verified. Outside port pairs:", boundary)


def add_face_band(link, first, second):
    normalize_crossing_labels(link)
    source = CrossingStrand(link.crossings[first[0]], first[1])
    destination = CrossingStrand(link.crossings[second[0]], second[1])
    assert any(source in face and destination.opposite() in face for face in dual_graph(link).vertices)
    return add_one_band(link, Band([first, second], [], -1))


def replay_moves(link, transcript):
    for move in transcript:
        if len(move) == 3:
            faces = {
                tuple((port.crossing.label, port.strand_index) for port in face): face
                for face in possible_type_III_moves(link)
            }
            reidemeister_III(link, faces[move])
        else:
            crossing = next(crossing for crossing in link.crossings if crossing.label == move[0])
            removed, _ = reidemeister_I_and_II(link, crossing)
            assert {crossing.label for crossing in removed} == set(move)
    link._rebuild(True)


def check_ribbon_bands():
    stevedore = add_face_band(Link(PD_44), (3, 2), (7, 3))
    assert len(stevedore.link_components) == 1
    replay_moves(stevedore, TO_STEVEDORE)
    assert stevedore.PD_code() == PD_STEVEDORE, stevedore.PD_code()

    unlink = add_face_band(Link(PD_STEVEDORE), (0, 2), (3, 1))
    assert len(unlink.link_components) == 2
    assert unlink.linking_number() == 0
    replay_moves(unlink, TO_UNLINK)
    assert not unlink.crossings
    assert unlink.unlinked_unknot_components == 2
    print("Two bands verified. The final link is the crossing-free two-component unlink.")


def pivots(matrix):
    matrix = [row[:] for row in matrix]
    diagonal = []
    for index, row in enumerate(matrix):
        pivot = row[index]
        diagonal.append(pivot)
        for r in range(index + 1, len(matrix)):
            for c in range(index + 1, len(matrix)):
                matrix[r][c] -= matrix[r][index] * row[c] / pivot
    return diagonal


def check_linking_form():
    matrix = [
        [Fraction(entry + SEIFERT_36[column][row]) for column, entry in enumerate(entries)]
        for row, entries in enumerate(SEIFERT_36)
    ]
    diagonal = pivots(matrix)
    determinant = prod(diagonal)
    signature = sum(1 if pivot > 0 else -1 for pivot in diagonal)
    inverse_entry = prod(pivots([row[1:] for row in matrix[1:]])) / determinant

    assert determinant == -67
    assert signature == -2
    assert inverse_entry == Fraction(-52, 67)
    assert pow(52, 33, 67) == 66
    assert [x for x in range(1, 67) if (-52 * x * x) % 67 == 1] == [3, 64]
    print("Seifert symmetrization verified. det=-67, signature=-2, linking=52/67.")


if __name__ == "__main__":
    assert Link("K11n36").PD_code() == PD_36
    assert Link("K11n44").PD_code() == PD_44
    check_mutation()
    check_ribbon_bands()
    check_linking_form()
