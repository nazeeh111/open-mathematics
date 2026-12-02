"""Check the ordinary commutations and the finite images of two decision subgroups."""

from argparse import ArgumentParser
from functools import cache, reduce
from itertools import combinations
from operator import xor
from pathlib import Path

from first_residual_module import Group
from tree_reduction import Terms


def span(vectors):
    result = {0}
    for vector in vectors:
        result.update(x ^ vector for x in tuple(result))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", type=Path)
    args = parser.parse_args()
    coords = {}
    for line in args.coordinates.read_text().splitlines():
        if line.startswith(("TERM ", "BASIS ")):
            _, name, vector = line.split()
            coords[name] = int(vector)

    terms = Terms(admissible_guards=True, class_six_guard=True)

    @cache
    def word(label):
        marks = [int(d) + 1 for d in label]
        return reduce(terms.bracket, marks)

    path = Path(__file__).with_name("hypercenter_six_equalities.txt")
    simple, central = [], []
    for line in path.read_text().splitlines():
        if " = " in line:
            lhs, rhs = line.split(" = ")
            simple.append([lhs, *(x for x in rhs.split() if x != "1" and not x.startswith("B"))])
            central.append(reduce(xor, (coords[x] for x in rhs.split() if x.startswith("B")), 0))
    assert [len(row) for row in simple] == [1, 1, 2, 4, 2, 4]

    def commute(left, right):
        assert terms.commutes(word(left), word(right)), (left, right)

    commute(simple[0][0], simple[1][0])
    for i in (2, 4):
        commute(*simple[i])
    a, b, c, d = simple[3]
    commute(a, b)
    commute(c, d)
    a, b, c, d = simple[5]
    commute(a, d)
    commute(b, d)

    def relabel(labels, images):
        return ["".join(images[int(d)] for d in label) for label in labels]

    # Coefficient factors always centralize the other factors, also after
    # relabeling. These four lists give the non-coefficient factors of E.
    elementary = [relabel(simple[0], "3012"), relabel(simple[1], "3021"),
                  relabel(simple[4], "0321"), simple[3][2:]]
    for left, right in combinations(elementary, 2):
        for u in left:
            for v in right:
                commute(u, v)
    # The third defect centralizes X=AD and Z=B times a coefficient.
    for u in simple[2]:
        for v in (simple[5][0], simple[5][3], simple[5][1]):
            commute(u, v)

    vectors = [[coords[x] for x in row] for row in simple]
    defects = [reduce(xor, row, z) for row, z in zip(vectors, central)]
    a, b, c, d = vectors[3]
    p, r = b ^ a, d ^ c ^ central[3]
    a, b, c, d = vectors[5]
    x, y, z = a ^ d, c, b ^ central[5]
    images = [span([p, r]), span([x, y, z])]  # All defects, including renamings, die in M.
    assert list(map(len, images)) == [2, 4]
    assert defects == [0]*6 and p == r and x ^ y == z
    print("Ordinary commutation checks passed. Image orders:", list(map(len, images)))
    assert len(set.union(*images)) == 5
    print("Size of the union in the maximal finite image:", len(set.union(*images)))

    model = Group()
    triple = model.multiply(model.multiply(1, 2), 3)
    power = triple
    for _ in range(2):
        power = model.multiply(power, power)
    assert power != 0 and model.multiply(power, power) == 0
    print("The universal product of three square-one generators has order 8.")


if __name__ == "__main__":
    main()
