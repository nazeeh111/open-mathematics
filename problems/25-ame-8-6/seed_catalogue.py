"""Generate Steane × AME(7,3) stabilizer-graph selectors.

Source: Danielsen's Database of Nonbinary Self-Dual Quantum Codes,
https://www.codetables.de/larsed/nonbinary/ and arXiv:1106.2428.
The available compressed prefix contains all 121 length-seven classes.
A graph stabilizer is (a, G a); modulo it a Pauli shift has a representative
Z^c. For each Fano triple S the prohibited condition is c_B in im(G_BS),
where B is the complement. Each output row keeps every surviving c, with
both signs. We quotient the 7! relative permutations by the Fano
automorphism group and check for additional ordinary graph automorphisms.
"""
import argparse
from bz2 import BZ2Decompressor
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

SITES = tuple(range(7))
EDGES = tuple(combinations(SITES, 2))
TRIPLES = tuple(combinations(SITES, 3))
PERMUTATIONS = tuple(permutations(SITES))
TRITS = tuple(product(range(3), repeat=7))
SIMPLEX_GENERATORS = (29, 39, 78)
ROOT = Path(__file__).resolve().parents[2]
CATALOGUE = ROOT / ".stackplus-review" / "ternary-codes.prefix.bz2"
DESTINATION = Path(__file__).with_name("seed_inputs.txt")


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [(v[i] * x) % 3 for x in v]
                break
            coefficient = v[i]
            v = [(x - coefficient * y) % 3 for x, y in zip(v, pivots[i])]
    return len(pivots)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def matrix(edges):
    adjacency = [[0] * 7 for _ in SITES]
    for i, j, weight in edges:
        adjacency[i][j] = adjacency[j][i] = weight
    return adjacency


def read_catalogue(archive):
    text = BZ2Decompressor().decompress(archive.read_bytes()[:524288]).decode("ascii")
    rows = [line.split("\t") for line in text.splitlines()]
    seven = [row for row in rows if row[0] == "7"]
    assert len(seven) == 121 and sum(row[1] == "I" for row in seven) == 73
    result = []
    for _, kind, distance, enumerator, _, edges in seven:
        weights = tuple(map(int, enumerator.strip("{}").split(",")))
        if weights[1:4] != (0, 0, 0):
            continue
        assert kind == "I" and int(distance) == 4
        parsed = []
        for edge in edges.split(","):
            weight, pair = edge.split("*") if "*" in edge else ("1", edge)
            i, j = map(int, pair.split("-"))
            parsed.append((i, j, int(weight)))
        g = matrix(parsed)
        reconstructed = Counter(
            sum(bool(v[i] or dot(g[i], v)) for i in SITES) for v in TRITS
        )
        assert tuple(reconstructed[i] for i in range(8)) == weights
        assert all(rank(cross(g, s)) == 3 for s in TRIPLES)
        result.append(g)
    assert len(result) == 2
    return result


def fano_lines():
    words = {0}
    for g in SIMPLEX_GENERATORS:
        words |= {x ^ g for x in words}
    return tuple(sorted(tuple(i for i in SITES if not (v >> i & 1))
                        for v in words if v))


FANO = fano_lines()


def placement_key(permutation):
    return tuple(sorted(tuple(sorted(permutation[i] for i in line)) for line in FANO))


def place(g, permutation):
    return [[g[i][j] for j in permutation] for i in permutation]


def cross(g, s):
    return [[g[i][j] for j in s] for i in SITES if i not in s]


def graph_automorphisms(g):
    return [p for p in PERMUTATIONS if all(g[p[i]][p[j]] == g[i][j] for i, j in EDGES)]


def complement_normal(g, line):
    b = tuple(i for i in SITES if i not in line)
    candidates = []
    for coefficients in product(range(3), repeat=4):
        if not any(coefficients) or next(x for x in coefficients if x) != 1:
            continue
        if not any(sum(g[i][j] * a for i, a in zip(b, coefficients)) % 3 for j in line):
            normal = [0] * 7
            for i, a in zip(b, coefficients):
                normal[i] = a
            candidates.append(normal)
    assert len(candidates) == 1
    return candidates[0]


def encode(c):
    return sum(x * 3**i for i, x in enumerate(c))


def selectors(g):
    normals = [complement_normal(g, line) for line in FANO]
    valid = tuple(sorted(encode(c) for c in TRITS if all(dot(n, c) for n in normals)))

    # Independent selector check by forming each column image directly.
    complements = [tuple(i for i in SITES if i not in s) for s in FANO]
    images = [{tuple(dot(row, a) for row in cross(g, s))
               for a in product(range(3), repeat=3)} for s in FANO]
    assert all(len(image) == 27 for image in images)
    direct = tuple(sorted(encode(c) for c in TRITS if all(
        tuple(c[i] for i in complement) not in image
        for complement, image in zip(complements, images))))
    assert direct == valid

    r = rank(normals)
    assert len(valid) == {6: 96, 7: 128}[r]
    return r, valid, normals


def alternative_basis_profile(g, normals):
    """Low-weight words for the three alternate rank-six-line extensions.

    In graph coordinates (a, z-Ga), the symplectic complement of the common
    six-dimensional span consists of (a, lambda*h), for h its unique normal
    line. The three other Lagrangians have h·a=tau*lambda. It suffices to
    inspect lambda=1, since negation covers lambda=2 and lambda=0 is common.
    """
    h, = (x for x in TRITS if any(x) and next(t for t in x if t) == 1
          and not any(dot(n, x) for n in normals))
    failed = Counter()
    for a in TRITS:
        weight = sum(bool(a[i] or (dot(g[i], a) + h[i]) % 3) for i in SITES)
        if weight <= 3:
            failed[dot(a, h)] += 1
    return tuple(failed[tau] for tau in range(3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?", default=CATALOGUE)
    parser.add_argument("--output", type=Path, default=DESTINATION)
    options = parser.parse_args()
    graphs = read_catalogue(options.archive)
    placements = {}
    for p in PERMUTATIONS:
        placements.setdefault(placement_key(p), p)
    assert len(placements) == 30
    assert sum(placement_key(p) == FANO for p in PERMUTATIONS) == 168
    lines = [
        "# Graph class, placement, 21 upper-triangle trits (lex i<j), rank, count, selectors.",
        "# Selectors are integer encodings sum_i c_i 3^i; column labels are Steane sites.",
        "# Representatives quotient Fano permutations and ordinary weighted graph automorphisms.",
    ]
    for cls, graph in enumerate(graphs):
        autos = graph_automorphisms(graph)
        representatives = 0
        all_profile, reduced_profile = Counter(), Counter()
        all_selectors = reduced_selectors = 0
        alternatives = Counter()
        for index, (key, p) in enumerate(sorted(placements.items())):
            g = place(graph, p)
            r, valid, normals = selectors(g)
            if r == 6:
                alternatives[alternative_basis_profile(g, normals)] += 1
            all_profile[r, bool(valid)] += 1
            all_selectors += len(valid)
            orbit = {placement_key(tuple(a[i] for i in p)) for a in autos}
            if key != min(orbit):
                continue
            representatives += 1
            reduced_profile[r, bool(valid)] += 1
            reduced_selectors += len(valid)
            upper = "".join(str(g[i][j]) for i, j in EDGES)
            lines.append(" ".join(map(str, (cls, index, upper, r, len(valid), *valid))))
        print(f"class {cls}: {len(autos)} weighted graph automorphisms, "
              f"{representatives}/30 placement reps, {reduced_selectors}/{all_selectors} selectors")
        print("  all rank/admissibility:", sorted(all_profile.items()))
        print("  reduced rank/admissibility:", sorted(reduced_profile.items()))
        assert all_profile == {(6, True): 14, (7, True): 16}
        assert alternatives == {(2, 0, 6) if cls == 0 else (2, 6, 0): 14}
        print("  rank-six alternate Lagrangian low-weight counts:", sorted(alternatives.items()))
    options.output.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
