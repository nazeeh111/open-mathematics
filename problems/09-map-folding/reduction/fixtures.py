"""Physical regression cases, including the matched 3 by 112 pair.

The short cases come from check_changing_page.py and include PR 11.
The negative certificates have no auxiliary order assumptions.
"""

import argparse
import gzip
import json
from pathlib import Path
import sys

from check_proofs import check_case
from local import Case
from reduce_map import Map, Strip
from verify import check_map, raw_edges


HERE = Path(__file__).resolve().parent
# The number of legal orders, not just the existence bit.
FIXTURES = [
    ('001010000111101000010000110', 0),
    ('101110110001010111010001100', 0),
    ('0000011011100011001000', 0),
    ('0111110011001110111101', 0), ('1110101101001101111010', 1),
    ('011101111101001110111111010', 0), ('111001100001111000111101010', 2),
    ('11001101111101001001001111101110', 0), ('11100110010001011011100111101100', 3),
    ('0100100010001000010001000100011010100', 0),
    ('0100100010000010010001000100001010101', 1),
    ('10001001011010011000010110110101001001001000010101000101101101', 0),
    ('101111101000', 3),
]


def test_from_bits(name, word):
    # Match the enumeration in MapFolding.segments (first the horizontal
    # creases, then the vertical ones, row-major within each group).
    edges = sorted(raw_edges(word), key=lambda e: (e[2] < 2, min(e[0], e[1])))
    return Case(name, 3 * ((len(word) + 3) // 5), edges)


def physical_cases():
    for i, (word, count) in enumerate(FIXTURES):
        if not count:
            yield test_from_bits(f'fixture{i}', word)
    pair = json.loads((HERE / 'pair.json').read_text())
    yield test_from_bits('reversed112', pair['nofold']['labels'])


def check_pair():
    pair = json.loads((HERE / 'pair.json').read_text())
    for i, key in enumerate(('fold', 'nofold')):
        spec = Strip((True,), (({i}, {1 - i}),))
        grid = Map(spec)
        word = pair[key]['labels']
        assert grid.n == pair[key]['width'] == 112
        assert word == grid.labels() and len(word) == 557
        if i == 0:
            stack = pair[key]['stack']
            assert stack == grid.lift([0, 1])
            assert grid.read(stack) == [0, 1]
            check_map(word, stack)
    print('Recomputed both label strings and checked the positive stack.')


def check_original():
    sys.path.insert(0, str(HERE.parent))
    from changing_page import count
    from closure import problem
    for word, expected in FIXTURES:
        n = (len(word) + 3) // 5
        edges, _ = problem(n, word)
        assert edges == list(raw_edges(word))
        k, order = count(n, word)
        assert k == expected
        if k:
            check_map(word, order)
    print('Compared the original recognizer on', len(FIXTURES), 'fixtures.')


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=Path)
    parser.add_argument('--original', action='store_true', help='also use the parent repository')
    args = parser.parse_args()
    check_pair()
    with gzip.open(HERE / 'physical.gz', 'rt', encoding='ascii') as fin:
        prefix, *records = fin.read().split('c proof ')
    assert not prefix
    for f, data in zip(physical_cases(), records, strict=True):
        print(f.name, check_case(f, data, args.emit), flush=True)
    if args.original:
        check_original()


if __name__ == '__main__':
    main()
