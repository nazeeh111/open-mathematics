"""Filter kernels on the q-module using actual endomorphisms of G4."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path

from first_residual_module import Group


def module_data(path):
    tails = {}
    for line in path.read_text().splitlines():
        if line.startswith("ORBIT_TERM "):
            _, word, vector = line.split()
            tails[word[7:]] = int(vector)
    expected = {"".join(word) for n in range(5) for word in product("012", repeat=n)}
    if tails.keys() != expected:
        raise ValueError("Incomplete adjacent-pair orbit table")
    basis = {}
    differences = {0: (0, 0, 0)}
    for tail, vector in tails.items():
        row = tuple(tails.get(tail + ch, 0) for ch in "012")
        if vector not in differences:
            basis[tail] = vector
            for other, old_row in tuple(differences.items()):
                differences[other ^ vector] = tuple(a ^ b for a, b in zip(row, old_row))
        if differences[vector] != row:
            raise ValueError("Inconsistent action on the binary module")
    assert len(differences) == 128
    return tails, basis, differences


def subspaces(kernel):
    spaces = {frozenset({0})}
    for v in sorted(kernel):
        for space in tuple(spaces):
            if v not in space:
                spaces.add(space | frozenset(v ^ x for x in space))
    return spaces


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("substitutions", type=Path)
    parser.add_argument("--overlap", type=Path, help="also apply the matched subgroup upper bound")
    args = parser.parse_args()
    tails, basis, differences = module_data(args.module)
    rank_three = Group()
    mul = rank_three.multiply

    def bracket(x, y):
        xy = mul(x, y)
        return mul(xy, xy)

    def act(vector, element):
        for mark in rank_three.words[element]:
            vector ^= differences[vector][mark]
        return vector

    @cache
    def action(element):
        return tuple(act(x, element) for x in range(128))

    # BFS order is shared with the exporter: Y=[a,b,c], then c, then a.
    y = bracket(bracket(1, 2), 3)
    subgroup = [0]
    for element in subgroup:
        for mark in (y, 3, 1):
            target = mul(element, mark)
            if target not in subgroup:
                subgroup.append(target)
    assert len(subgroup) == 32
    assert act(tails[""], y) ^ tails[""] == tails["102"]
    assert differences[tails["102"]][1] == tails["1201"]
    lookup = defaultdict(set)
    orbit_products = [0]
    lines = args.substitutions.read_text().splitlines()
    if "END_VARIANTS" not in lines:
        raise ValueError("Incomplete local substitution file")
    for line in lines:
        if line.startswith("EB "):
            vector = act(tails[""], subgroup[int(line.split()[1])])
            orbit_products += [x ^ vector for x in orbit_products]
        if line.startswith(("EM ", "EV ")):
            i, j, k, value = map(int, line.split()[1:])
            lookup[subgroup[i], subgroup[j], subgroup[k]].add(orbit_products[value])

    if len(orbit_products) != 2 or orbit_products[1] != tails[""]:
        raise ValueError("Expected q to centralize the marked triple H")

    square_one = [x for x in subgroup if mul(x, x) == 0]
    patterns = set()
    triples = set()
    for a in square_one:
        for b in [0, *rank_three.involutions]:
            ab = bracket(a, b)
            for c in square_one:
                derived = bracket(ab, c)
                if derived and a and c and derived in subgroup:
                    triples.add((subgroup.index(derived)+1, subgroup.index(a)+1, subgroup.index(c)+1))
                for q_image in lookup.get((derived, a, c), ()):
                    if q_image:
                        patterns.add((q_image, action(a), action(b), action(c)))

    fixture = Path(__file__).with_name("first_obstruction_triples.g").read_text()
    expected = literal_eval(fixture.split(":=", 1)[1].strip().rstrip(";"))
    assert sorted(triples) == list(map(tuple, expected))

    # The two independent image vectors are q and [q,b]. All tails
    # of length two or more die in the rank-two finite-image module.
    kernel = {0}
    for tail, vector in basis.items():
        if len(tail) >= 2:
            kernel.update(x ^ vector for x in tuple(kernel))
    assert len(kernel) == 32
    candidates = [s for s in subspaces(kernel)
                  if all(d in s for x in s for d in differences[x])]
    assert len(candidates) == 16
    for q_image, *matrices in sorted(patterns):
        linear = {0: 0}
        for tail, vector in basis.items():
            image = q_image
            for ch in tail:
                image ^= matrices[int(ch)][image]
            for x, old_image in tuple(linear.items()):
                linear[x ^ vector] = old_image ^ image
        errors = {linear[differences[v][i]] ^ linear[v] ^ matrices[i][linear[v]]
                  for v in basis.values() for i in range(3)}
        candidates = [s for s in candidates
                      if errors <= s and all(linear[x] in s for x in s)]
    if args.overlap:
        projection = {0: 0}
        for line in args.overlap.read_text().splitlines():
            if line.startswith("OVERLAP_VECTOR "):
                _, label, image = line.split()
                v = tails[label[1:]]
                if v in projection:
                    raise ValueError("Repeated or dependent overlap basis vector")
                for x, old_image in tuple(projection.items()):
                    projection[x ^ v] = old_image ^ int(image)
        if len(projection) != 128:
            raise ValueError("Incomplete module projection from the overlap")
        required = {x for x, image in projection.items() if image == 0}
        candidates = [space for space in candidates if required <= space]
    assert frozenset(kernel) in candidates
    first_defect = tails["12"]
    counts = Counter((7 - (len(s).bit_length() - 1), first_defect in s) for s in candidates)
    print("Nonzero substitution action patterns:", len(patterns))
    print("Candidate kernels:", len(candidates))
    print("Rank, killing, preserving:")
    for rank in range(2, 8):
        print(rank, counts[rank, True], counts[rank, False])
    # Compute the true orbit size conditionally on each kernel. Quotient
    # vectors are represented by the least integer in their additive coset.
    orbit_by_rank = set()
    for space in candidates:
        def representative(x):
            return min(x ^ k for k in space)
        orbit = [representative(tails[""])]
        visited = set(orbit)
        for v in orbit:
            for increment in differences[v]:
                conjugate = representative(v ^ increment)
                if conjugate not in visited:
                    visited.add(conjugate)
                    orbit.append(conjugate)
        # The marked D8 conjugated by b acts on the fibre above q in M.
        dihedral = [representative(tails[""])]
        seen_dihedral = set(dihedral)
        for v in dihedral:
            for mark in (0, 2):
                w = v
                for letter in (1, mark, 1):
                    w ^= differences[w][letter]
                w = representative(w)
                if w not in seen_dihedral:
                    seen_dihedral.add(w)
                    dihedral.append(w)
        fibre = {representative(tails[""] ^ k) for k in kernel}
        assert seen_dihedral == fibre
        dimension = 8 - len(space).bit_length()
        assert len(orbit) == 2 ** (dimension - 1)
        orbit_by_rank.add((dimension, len(orbit)))
    print("Module rank and F-orbit size:", sorted(orbit_by_rank))
    forced = set.intersection(*(set(s) for s in candidates))
    print("Forced zero tails:", sorted(t for t, v in tails.items() if v and v in forced))


if __name__ == "__main__":
    main()
