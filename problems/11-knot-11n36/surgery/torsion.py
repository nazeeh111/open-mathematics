"""Twisted simplicial chain torsion of the branched cover over a prime field."""
from itertools import combinations

import regina
import snappy


def boundaries(triangulation):
    """Return columns of (row, orientation, edge index, edge orientation)."""
    assert triangulation.countVertices() == 1
    reps = []
    for dim in range(4):
        if dim == 3:
            reps.append([(tet, tuple(range(4))) for tet in triangulation.tetrahedra()])
            continue
        entries = []
        for face in triangulation.faces(dim):
            emb = face.embedding(0)
            entries.append((emb.simplex(), tuple(emb.vertices()[i] for i in range(dim+1))))
        reps.append(entries)
    arrays = {}
    for dim in (1, 2, 3):
        columns = []
        for tet, vertices in reps[dim]:
            column = []
            for omit in range(dim+1):
                face = vertices[:omit] + vertices[omit+1:]
                if dim == 1:
                    index = face[0]
                elif dim == 2:
                    index = regina.Edge3.edgeNumber[face[0]][face[1]]
                else:
                    index = next(i for i in range(4) if i not in face)
                in_tet = tet.faceMapping(dim-1, index)
                ordering = [face.index(in_tet[i]) for i in range(dim)]
                inversions = sum(a > b for a, b in combinations(ordering, 2))
                direction = (-1)**(omit + inversions)
                start, end = vertices[0], in_tet[0]
                if start == end:
                    edge, sign = 0, 0
                else:
                    edge_index = regina.Edge3.edgeNumber[start][end]
                    edge = tet.edge(edge_index).index()
                    sign = 1 if tet.edgeMapping(edge_index)[0] == start else -1
                column.append((tet.face(dim-1, index).index(), direction, edge, sign))
            columns.append(column)
        arrays[dim] = columns
    return [len(rep) for rep in reps], arrays


def matrix(columns, rows, character=None, root=1, prime=67):
    mat = [[0]*len(columns) for _ in range(rows)]
    for j, column in enumerate(columns):
        for i, sign, edge, orientation in column:
            weight = pow(root, orientation*character[edge], prime) if character else 1
            mat[i][j] = (mat[i][j] + sign*weight) % prime
    return mat


def independent_columns(mat, prime):
    arr = [row.copy() for row in mat]
    pivots = []
    for j in range(len(arr[0])):
        rank = len(pivots)
        i = next((i for i in range(rank, len(arr)) if arr[i][j] % prime), None)
        if i is None:
            continue
        arr[rank], arr[i] = arr[i], arr[rank]
        pivot = arr[rank]
        pivot[:] = [(x * pow(pivot[j], -1, prime)) % prime for x in pivot]
        for i, row in enumerate(arr):
            if i != rank and row[j]:
                factor = row[j]
                row[:] = [(x - factor*y) % prime for x, y in zip(row, pivot)]
        pivots.append(j)
    return pivots, arr


def character67(columns, edges):
    equations = [list(row) for row in zip(*matrix(columns, edges))]
    pivots, echelon = independent_columns(equations, 67)
    free, = set(range(edges)) - set(pivots)
    character = [0]*edges
    character[free] = 1
    for i, j in enumerate(pivots):
        character[j] = -echelon[i][free] % 67
    return character


def determinant(arr, prime):
    arr = [row.copy() for row in arr]
    det = 1
    for j in range(len(arr)):
        i = next(i for i in range(j, len(arr)) if arr[i][j] % prime)
        if i != j:
            arr[i], arr[j] = arr[j], arr[i]
            det = -det
        pivot = arr[j][j]
        det = det*pivot % prime
        inverse = pow(pivot, -1, prime)
        for i in range(j+1, len(arr)):
            factor = arr[i][j]*inverse % prime
            for k in range(j+1, len(arr)):
                arr[i][k] = (arr[i][k] - factor*arr[j][k]) % prime
    return det % prime


def torsion(dimensions, arrays, character, root, prime):
    mats = {i: matrix(arrays[i], dimensions[i-1], character, root, prime) for i in arrays}
    for k in (2, 3):
        assert all(sum(x*y for x, y in zip(row, col)) % prime == 0
                   for row in mats[k-1] for col in zip(*mats[k]))
    pivots = {i: independent_columns(mat, prime)[0] for i, mat in mats.items()}
    pivots[0] = pivots[4] = []
    answer = 1
    for k, size in enumerate(dimensions):
        assert len(pivots[k+1]) + len(pivots[k]) == size
        base = [[mats[k+1][i][j] for j in pivots[k+1]] +
                [int(i == j) for j in pivots[k]] for i in range(size)]
        exponent = 1 if k % 2 else -1
        answer = answer * pow(determinant(base, prime), exponent, prime) % prime
    return answer


def spectrum(triangulation, prime=269, powers=range(1, 67)):
    dimensions, arrays = boundaries(triangulation)
    chi = character67(arrays[2], dimensions[1])
    root = next(x for x in range(2, prime) if pow(x, 67, prime) == 1)
    return root, [torsion(dimensions, arrays, chi, pow(root, i, prime), prime)
                  for i in powers]


def branched_cover(name):
    exterior = snappy.Link(name).exterior()
    exterior.dehn_fill((2, 0))
    cover, = exterior.covers(2, cover_type="cyclic")
    assert tuple(cover.cusp_info("filling")[0]) == (1., 0.)
    return regina.Triangulation3(cover.filled_triangulation()._to_string())


ISOSIG = "lLLALAMPcbddcfggijjkkdwjjctuaisqs"
CANDIDATE = [
    1, -1, 1, -1, 1, -1, 1, 0, -1, 1, 0, -1, 1,
    0, -1, 1, 0, -1, 1, 0, 0, 0, 0, -1, 1,
]


def equivalent(expected, actual, root, prime):
    """Compare character spectra up to a common ± root^k and rescaling χ."""
    for unit in (1, -1):
        for multiplier in range(1, 67):
            define_phase = actual[0] * pow(unit * expected[multiplier - 1], -1, prime) % prime
            if pow(define_phase, 67, prime) != 1:
                continue
            if all(a == unit * pow(define_phase, i, prime)
                   * expected[(i * multiplier) % 67 - 1] % prime
                   for i, a in enumerate(actual, start=1)):
                yield unit, multiplier, define_phase


def predicted(coefficients, root, prime):
    values = []
    for character in range(1, 67):
        z = pow(root, character, prime)
        numer = coefficients[0] + sum(a * (pow(z, i, prime) + pow(z, -i, prime))
                                      for i, a in enumerate(coefficients[1:], 1))
        denom = (1 - z) * (1 - pow(z, -1, prime))
        values.append(numer * pow(denom, -1, prime) % prime)
    return values


def main():
    triangulation = regina.Triangulation3.fromIsoSig(ISOSIG)
    assert triangulation.isValid() and triangulation.isClosed()
    assert str(triangulation.homology()) == "Z_67"
    print("Pinned isomorphism signature", ISOSIG)
    graph = regina.BlockedSFSTriple.recognise(triangulation)
    assert graph
    print(graph.manifold())
    for prime in (269, 1609):
        root, observed = spectrum(triangulation, prime)
        matches = list(equivalent(predicted(CANDIDATE, root, prime), observed, root, prime))
        assert matches
        print("Prime, root, spectrum:", prime, root, observed)
        print("Candidate matches:", matches)

    # Triangulating the same cover again can change both the basis and χ.
    fresh = branched_cover("11n36")
    fresh.simplify()
    root, fresh_spectrum = spectrum(fresh, 269, range(1, 9))
    assert list(equivalent(predicted(CANDIDATE, root, 269), fresh_spectrum, root, 269))
    lens = regina.Example3.lens(67, 1)
    root, lens_spectrum = spectrum(lens, 269, range(1, 9))
    assert list(equivalent(predicted([1], root, 269), lens_spectrum, root, 269))
    print("Fresh orbifold cover and L(67,1) control matched.")


if __name__ == "__main__":
    main()
