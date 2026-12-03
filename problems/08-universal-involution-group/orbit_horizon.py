"""Replay the weight-five conjugacy action modulo the 116 upper-central lifts."""
from argparse import ArgumentParser
from functools import cache
from itertools import permutations, product
from pathlib import Path

from first_residual_module import Group
from tree_reduction import Terms


def insert(basis, value, label=0):
    while value:
        key = value.bit_length()
        if key not in basis:
            basis[key] = value, label
            return True
        pivot, tag = basis[key]
        value ^= pivot
        label ^= tag
    return False


def coordinates(basis, value):
    label = 0
    while value:
        pivot, tag = basis[value.bit_length()]
        value ^= pivot
        label ^= tag
    return label


def rank(values):
    pivots = {}
    for value in values:
        insert(pivots, value)
    return len(pivots)


def act(value, word):
    # Basis vectors are words without repeated letters on b,c,d.
    for letter in word:
        if letter != '0':
            difference = 0
            for i, suffix in enumerate(BASIS):
                if letter not in suffix and value & (1 << i):
                    difference ^= 1 << INDEX[suffix + letter]
            value ^= difference
    return value


BASIS = [''.join(p) for n in range(4) for p in permutations('123', n)]
INDEX = {word: i for i, word in enumerate(BASIS)}


def verify_coordinates(path):
    lines = [line.split() for line in path.read_text().splitlines()]
    data = {w: int(v) for tag, w, v in (r for r in lines if len(r) == 3)
            if tag in ('TERM', 'BASIS')}
    central = [data[f'B{i}'] for i in range(1, 117)]
    assert rank(central) == 116
    terms = Terms(admissible_guards=True)

    @cache
    def node(word):
        if len(word) == 1:
            return int(word) + 1
        parent, mark = node(word[:-1]), int(word[-1]) + 1
        return 0 if not parent or terms.commutes(parent, mark) else terms.bracket(parent, mark)

    # s has nonzero grade five. All nonempty tails lie in the exported
    # elementary gamma_6; one fresh bit gives the independent s direction.
    assert all(0 <= v < 1 << 208 for v in data.values())
    values = {'': 1 << 208}
    representatives = {}
    for n in range(1, 6):
        for letters in product('0123', repeat=n):
            tail = ''.join(letters)
            word = '01230' + tail
            k = node(word)
            values[tail] = data[representatives.setdefault(k, word)] if k else 0
    assert rank(values.values()) == 61
    basis = {}
    for v in central:
        insert(basis, v)
    for i, tail in enumerate(BASIS):
        assert insert(basis, values[tail], 1 << i)
    for tail, value in values.items():
        expected = (1 << INDEX[tail]) if tail in INDEX else 0
        assert coordinates(basis, value) == expected, tail
    return values, central


def orbit(seed, words, with_shells=False):
    seen = set(seed)
    layer = set(seed)
    shells = []
    while layer:
        shells.append(len(layer))
        layer = {act(v, w) for v in layer for w in words} - seen
        seen.update(layer)
    return (seen, shells) if with_shells else seen



def verify_triple_stabilizer():
    group = Group()
    mul = group.multiply
    center = {h for h in range(2048) if all(mul(h, j) == mul(j, h) for j in (1, 2, 3))}
    generated = {0}
    for word in ('1231', '1232', '1323'):
        h = int(word[0])
        for letter in word[1:]:
            pair = mul(h, int(letter))
            h = mul(pair, pair)
        assert h not in generated
        generated.update([mul(x, h) for x in generated])
    stabilizer = {h for h, word in enumerate(group.words)
                  if act(1, ''.join(str(x + 1) for x in word)) == 1}
    assert len(center) == 8 and center == generated == stabilizer

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('coordinates', type=Path, help='output of seed_image_coordinates.g')
    args = parser.parse_args()
    verify_coordinates(args.coordinates)
    verify_triple_stabilizer()
    full, shells = orbit({1}, '0123', True)
    assert shells == [1, 3, 6, 12, 21, 36, 51, 57, 46, 20, 3]
    assert len(full) == 256 and rank(full) == 16
    # Y=[[a,b],c] acts trivially here, since a acts trivially.
    layer = orbit({1}, '023')
    sizes, ranks = [], []
    while True:
        sizes.append(len(layer))
        ranks.append(rank(layer))
        if layer == full:
            break
        layer = orbit(layer | {act(v, '1') for v in layer}, '023')
    assert sizes == [8, 72, 176, 240, 256] and ranks == [5, 16, 16, 16, 16]
    print('Normal-closure ranks before and after quotienting: 61, 16')
    print('Ordinary marking-distance shells:', shells)
    print('Orbit sizes and ranks by number of b letters:', sizes, ranks)


if __name__ == '__main__':
    main()
