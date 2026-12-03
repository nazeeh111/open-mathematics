"""Produce sufficient conjugator tests using dihedral subgroups of the marked triple."""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path
from itertools import combinations

from adjacent_relative_table import candidate_table
from first_residual_module import Group
from orbit_horizon import act, coordinates, insert, verify_coordinates


def subgroup(generators, multiply):
    reached = {0}
    queue = [0]
    for x in queue:
        for y in generators:
            z = multiply(x, y)
            if z not in reached:
                reached.add(z)
                queue.append(z)
    return reached


def verify_local_generation(group):
    mul = group.multiply
    conjugates = []
    for h in subgroup([2, 3], mul):
        inv = 0
        for letter in reversed(group.words[h]):
            inv = group.right_marks[letter][inv]
        conjugates.append(mul(mul(inv, 1), h))
    assert len(set(conjugates)) == 8
    target = subgroup(conjugates, mul)
    assert len(target) == 256
    for seven in combinations(conjugates, 7):
        assert subgroup(seven, mul) == target



def verify_first_word():
    # Adjacent marking X,Y,a,d. Both compared words erase to the identity
    # when X is deleted, so their verified twisted endpoints compare them.
    table, _ = candidate_table()

    def comm(left, right):
        return left[::-1] + right[::-1] + left + right

    def endpoint(word):
        state = 0
        for mark in word:
            state = table[state][mark]
        return state

    x, y, a, d = [(i,) for i in range(4)]
    s = comm(comm(y, d), a)
    assert endpoint(comm(x, s)) == endpoint(comm(comm(comm(x, d), y), a)) == 102


def export_equations(path, guards):
    values, central = verify_coordinates(path)
    basis = {}
    for i, v in enumerate(central):
        assert insert(basis, v, 1 << i)

    def comm(left, right):
        return left[::-1] + right[::-1] + left + right

    def coefficient(word):
        # Multiply the tail polynomial successively by (1 + delta_j).
        # Tails of length six vanish in M because s has weight five.
        tails = {''}
        for j in word:
            tails ^= {tail + j for tail in tails if len(tail) < 5}
        value = values['']
        for tail in tails:
            value ^= values[tail]
        mask = coordinates(basis, value)
        return ' '.join(f'B{i+1}' for i in range(116) if mask & (1 << i)) or '1'

    tr = str.maketrans('0123', 'abcd')
    for code in ('1231', '1232', '1323'):
        word = code[0]
        for j in code[1:]:
            word = comm(word, j)
        print(f'[s,[{",".join(code.translate(tr))}]] = {coefficient(word)}')
    for h in guards:
        print(f'[s,a^({h.translate(tr)})] = {coefficient(h[::-1] + "0" + h)}')

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true', help='print the words h for the checks [s,a^h]')
    parser.add_argument('--equations', type=Path, metavar='COORDINATES',
                        help='print the ordinary candidate equations with their finite-image lift coefficients')
    args = parser.parse_args()
    group = Group()
    verify_local_generation(group)
    verify_first_word()
    words = [''.join(str(i + 1) for i in w) for w in group.words]
    images = [act(1, w) for w in words]
    vertices = list(dict.fromkeys(images))
    index = {v: i for i, v in enumerate(vertices)}
    reps = [images.index(v) for v in vertices]
    product = [[index[images[group.multiply(i, j)]] for j in reps] for i in reps]
    involutions = {index[images[g]] for g in group.involutions}
    dihedrals = set()
    for i, j in combinations(involutions, 2):
        rotation = product[i][j]
        square = product[rotation][rotation]
        if square:
            powers = [0, rotation, square, product[rotation][square]]
            dihedrals.add(tuple(sorted(powers + [product[k][i] for k in powers])))
    blocks = sorted({tuple(sorted(product[x][h] for x in d))
                     for d in dihedrals for h in range(256)})
    assert len(dihedrals) == 72 and len(blocks) == 2304
    incident = [[] for _ in vertices]
    for i, block in enumerate(blocks):
        assert len(set(block)) == 8
        for v in block:
            incident[v].append(i)

    def close(seed):
        reached = set(seed)
        queue = deque(seed)
        counts = [0] * len(blocks)
        while queue:
            x = queue.popleft()
            for i in incident[x]:
                counts[i] += 1
                if counts[i] == 7:
                    for y in blocks[i]:
                        if y not in reached:
                            reached.add(y)
                            queue.append(y)
        return reached

    free = subgroup([index[images[2]], index[images[3]]], lambda x, y: product[x][y])
    tests = []
    covered = close(free)
    for i in range(256):
        if i not in covered:
            tests.append(i)
            covered = close(free.union(tests))
    assert len(free) == 8 and len(tests) == 65 and len(covered) == 256
    assert max(len(words[reps[i]]) for i in tests) == 6
    if args.equations:
        export_equations(args.equations, [words[reps[i]] for i in tests])
        return
    print('Three central checks, 65 conjugator checks, maximum conjugator length six.')
    if args.list:
        for i in tests:
            print(words[reps[i]].translate(str.maketrans('123', 'bcd')))


if __name__ == '__main__':
    main()
