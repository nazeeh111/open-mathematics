"""Enumerate one-component band surgeries along face-simple dual paths."""

import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from math import isqrt
from pathlib import Path
import random

from cypari import pari
import regina
import snappy
from spherogram.links.bands.core import Band, add_one_band, normalize_crossing_labels
from spherogram.links.links_base import CrossingStrand
from spherogram.links.simplify import random_reverse_move


def dual_data(link):
    """Retain each incidence and each parallel dual edge."""
    endpoints = defaultdict(list)
    faces = sorted(link.dual_graph().vertices, key=lambda face: face.label)
    for face in faces:
        for crossing_strand in face:
            endpoints[crossing_strand.strand_label()].append(
                (face.label, crossing_strand)
            )
    incidences = defaultdict(list)
    for edge, occurrences in sorted(endpoints.items()):
        first, second = occurrences
        incidences[first[0]].append((edge, first[1], second[0]))
        incidences[second[0]].append((edge, second[1], first[0]))
    return incidences


def band_paths(link, max_core):
    """Yield all face-simple paths, orienting by increasing endpoint edge."""
    incidences = dual_data(link)

    def extend(start_edge, start_strand, visited, internal):
        face = visited[-1]
        for edge, strand, other_face in incidences[face]:
            if edge > start_edge:
                yield (start_strand, *internal, strand.opposite())
            if len(internal) < max_core and edge != start_edge and other_face not in visited:
                yield from extend(
                    start_edge, start_strand, (*visited, other_face),
                    (*internal, strand.opposite()),
                )

    for face, boundary in sorted(incidences.items()):
        for edge, strand, _ in boundary:
            yield from extend(edge, strand, (face,), ())


def repeated_face_paths(link, max_core):
    """Yield extra edge-simple paths with noninterleaving chords in each face."""
    incidences = dual_data(link)
    faces = sorted(link.dual_graph().vertices, key=lambda face: face.label)
    positions = {
        (face.label, strand): i for face in faces for i, strand in enumerate(face)
    }
    opposite_incidence = {
        (edge, face): strand for face, boundary in incidences.items()
        for edge, strand, _ in boundary
    }
    chords = defaultdict(list)

    def extend(start_edge, first, face, incoming, edges, internal, visited):
        start_position = positions[face, incoming]
        for edge, strand, other in incidences[face]:
            if edge in edges:
                continue
            end_position = positions[face, strand]
            left, right = sorted((start_position, end_position))
            # On a disk, two chords meet exactly when their endpoints alternate.
            if any((left < a < right) != (left < b < right) for a, b in chords[face]):
                continue
            if edge > start_edge and len(set(visited)) < len(visited):
                yield (first, *internal, strand.opposite())
            if len(internal) < max_core:
                chords[face].append((left, right))
                yield from extend(
                    start_edge, first, other, opposite_incidence[edge, other],
                    (*edges, edge), (*internal, strand.opposite()), (*visited, other),
                )
                chords[face].pop()

    for face, boundary in sorted(incidences.items()):
        for edge, strand, _ in boundary:
            yield from extend(edge, strand, face, strand, (edge,), (), (face,))


def fox_milnor_possible(coefficients):
    """Reject reciprocal irreducible factors of odd multiplicity."""
    factors = pari.Polrev(coefficients).factor()
    for factor, exponent in zip(factors[0], factors[1]):
        if int(exponent) % 2:
            coeffs = list(factor.Vecrev())
            reverse = coeffs[::-1]
            if coeffs == reverse or coeffs == [-value for value in reverse]:
                return False
    return True


def goeritz(diagram):
    faces = diagram.faces()
    face_of = {strand: i for i, face in enumerate(faces) for strand in face}
    neighbors = defaultdict(set)
    edges = []
    for crossing in diagram.crossings:
        for index, sign in enumerate((1, -1)):
            left = face_of[CrossingStrand(crossing, index)]
            right = face_of[CrossingStrand(crossing, index + 2)]
            neighbors[left].add(right)
            neighbors[right].add(left)
            edges.append((left, right, sign, crossing.sign))
    color = set()
    pending = [0]
    while pending:
        face = pending.pop()
        if face not in color:
            color.add(face)
            pending.extend(neighbors[face] - color)
    if len(color) > len(faces) - len(color):
        color = set(range(len(faces))) - color
    root, *other_faces = sorted(color)
    vertex = {face: i for i, face in enumerate(other_faces)}
    size = len(other_faces)
    entries = [0] * size**2
    correction = 0
    for left, right, sign, crossing_sign in edges:
        if left not in color:
            continue
        assert right in color
        if sign == crossing_sign:
            correction += sign
        if left == right:
            continue
        if left != root:
            i = vertex[left]
            entries[i * size + i] -= sign
        if right != root:
            j = vertex[right]
            entries[j * size + j] -= sign
        if left != root and right != root:
            entries[i * size + j] += sign
            entries[j * size + i] += sign
    return pari.matrix(size, size, entries), correction


def alexander_data(diagram):
    polynomial = regina.Link.fromPD(diagram.PD_code(min_strand_index=1)).alexander()
    return [int(str(polynomial[i])) for i in range(polynomial.degree() + 1)]


def diagrams(knot, count, moves, seed):
    first = snappy.Link(knot)
    yield first
    random.seed(seed)
    for _ in range(count):
        alternative = first.copy()
        for _ in range(moves):
            random_reverse_move(alternative, random.choice((1, 2)), len(alternative.crossings))
        alternative._rebuild()
        yield alternative


def trial_specs(link, args):
    """Yield one ordered job per band, with its path number."""
    enumerate_paths = repeated_face_paths if args.repeated_faces else band_paths
    for path_number, path in enumerate(enumerate_paths(link, args.max_core)):
        # A traversed strand cannot also be the terminal edge. Such paths
        # require ordering multiple new points on the same original edge.
        if path[-1].strand_label() in {strand.strand_label() for strand in path[1:-1]}:
            continue
        core = len(path) - 2
        coordinates = [(strand.crossing.label, strand.strand_index) for strand in path]
        first, last = path[0], path[-1]
        # The other parity produces a two-component oriented saddle.
        parity = int((first == first.oriented()) != (last == last.oriented()))
        for twist in range(-args.max_twists, args.max_twists + 1):
            if twist % 2 != parity:
                continue
            for over in product((False, True), repeat=core):
                yield path_number, (coordinates, over, twist)


def evaluate_band(link, spec, args, row, index, cache=None):
    coordinates, over, twist = spec
    core = len(over)
    band = Band(coordinates, over, twist)
    diagram = add_one_band(link, band)
    assert len(diagram.link_components) == 1, band
    row["bands"] += 1
    matrix, correction = goeritz(diagram)
    determinant = abs(int(matrix.matdet()))
    if isqrt(determinant)**2 != determinant:
        return None
    row["square_det"] += 1
    coefficients = alexander_data(diagram)
    assert determinant == abs(sum((-1)**i * a for i, a in enumerate(coefficients)))
    if not fox_milnor_possible(coefficients):
        return None
    row["fox_milnor"] += 1
    positive, negative = map(int, matrix.qfsign())
    signature = -(positive - negative + correction)
    after_band = diagram.PD_code()
    result = {
        "diagram": index, "core": core, "band": coordinates,
        "strand_under_band": over, "half_twists": twist,
        "determinant": determinant, "alexander": coefficients, "signature": signature,
        "banded_pd": after_band,
    }
    if args.algebra_only:
        if signature == 0:
            row["signature_zero"] += 1
        return result
    diagram.simplify("level", type_III_limit=50)
    result["simplified_pd"] = diagram.PD_code()
    if not diagram.crossings:
        result["unknot_diagram"] = True
        row["unknot_diagram"] += 1
    elif signature == 0:
        row["signature_zero"] += 1
        hfk = cache.hfk(diagram) if cache else diagram.knot_floer_homology()
        for key in ("tau", "epsilon", "nu", "seifert_genus"):
            result[key] = hfk[key]
        if hfk["tau"] == 0 and hfk["epsilon"] == 0:
            row["tau_epsilon_zero"] += 1
            if args.identify:
                exterior = diagram.exterior()
                result["solution_type"] = exterior.solution_type(enum=True)
                if result["solution_type"] in {1, 2}:
                    if cache:
                        result["ribbon_cache"] = cache.ribbon(exterior)
                    else:
                        match = snappy.RibbonLinks.identify(exterior, extends_to_link=True)
                        result["ribbon_cache"] = match.name() if match else None
                    if result["ribbon_cache"]:
                        row["ribbon_cache"] += 1
            summands = diagram.deconnect_sum()
            if len(summands) > 1:
                result["summand_pds"] = [summand.PD_code() for summand in summands]
    return result


def run_diagram(link, args, output, index):
    normalize_crossing_labels(link)
    initial_pd = link.PD_code()
    stats = defaultdict(Counter)
    print(json.dumps({"diagram": index, "input_pd": initial_pd}), file=output, flush=True)
    random.seed(args.seed + index)
    last_path = None
    for path_number, spec in trial_specs(link, args):
        row = stats[len(spec[1])]
        if path_number != last_path:
            row["paths"] += 1
            last_path = path_number
        result = evaluate_band(link, spec, args, row, index)
        if result is not None:
            print(json.dumps(result), file=output, flush=True)
    print(json.dumps({"diagram": index, "counts": dict(sorted(stats.items()))}), file=output, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("knot")
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-core", type=int, default=3)
    parser.add_argument("--max-twists", type=int, default=5)
    parser.add_argument("--variants", type=int, default=0)
    parser.add_argument("--moves", type=int, default=3)
    parser.add_argument("--seed", type=int, default=11036)
    parser.add_argument("--identify", action="store_true")
    parser.add_argument("--repeated-faces", action="store_true")
    parser.add_argument("--algebra-only", action="store_true")
    args = parser.parse_args()
    with args.output.open("w") as output:
        settings = {name: value for name, value in vars(args).items() if name != "output"}
        settings.update(snappy=snappy.__version__, regina=regina.versionString())
        print(json.dumps(settings), file=output, flush=True)
        inputs = list(diagrams(args.knot, args.variants, args.moves, args.seed))
        for index, link in enumerate(inputs):
            run_diagram(link, args, output, index)


if __name__ == "__main__":
    main()
