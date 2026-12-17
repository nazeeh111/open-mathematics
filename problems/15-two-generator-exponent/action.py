#!/usr/bin/env python3
"""Evaluate words in the three explicit permutations from paper.tex.

Letters x, y, z denote R_0, R_1, R_2. Uppercase denotes the inverse.
Each nonzero entry of support is the set of active basis bits in one
block (h,j), stored as a 256-bit integer indexed by the translation A.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
from random import Random
from rebuild_certificate import H, I, RANK_ONE, det, inverse, mm, read_rows, representative, scalar


TABLE = read_rows(Path(__file__).with_name('paper.tex'))
TAGS = {l: j for j, l in enumerate('xyz')}
STEPS = (I, 45, 47)
ROOT = (0, I, {}, 0)


@lru_cache(maxsize=None)
def differences(h, j):
    """Nonzero differences on which the symmetric form has value one."""
    bits = TABLE[representative(h)][j] >> 28
    return tuple(mm(h, t) for i, t in enumerate(RANK_ONE) if bits >> i & 1)


@lru_cache(maxsize=None)
def label(a, h, j):
    # Orient the basis by triples (h,j,A). Only entries in this block
    # contribute. The predecessors at difference t have index a XOR t.
    before = sum(1 << (a ^ t) for t in differences(h, j) if (a ^ t) < a)
    y = mm(inverse(h), a)
    return scalar(y, j, TABLE[representative(h)][j]), before


def run(word, power=1, start=ROOT):
    if power < 0:
        raise ValueError('use uppercase letters for inverses')
    a, h, initial, s = start
    support = initial.copy()
    steps = [(TAGS[ch.lower()], ch.isupper()) for ch in word]
    for _ in range(power):
        for j, backwards in steps:
            if backwards:
                if j == 0:
                    a ^= h
                else:
                    h = mm(h, inverse(STEPS[j]))
            c, before = label(a, h, j)
            occupied = support.get((h, j), 0)
            # Inverting a basis label negates its scalar. The diagonal
            # is zero, and the same mod-eight cross term is still added.
            s = (s + (-c if backwards else c) + 4 * (occupied & before).bit_count()) % 8
            occupied ^= 1 << a
            if occupied:
                support[h, j] = occupied
            else:
                support.pop((h, j), None)
            if not backwards:
                if j == 0:
                    a ^= h
                else:
                    h = mm(h, STEPS[j])
    return a, h, support, s


def self_test():
    def check(ok, what):
        if not ok:
            raise ValueError(what)

    check(run('x', 8) == (0, I, {}, 4), 'R0 eighth power')
    check(run('xxy', 12) == (0, I, {}, 4), 'mixed twelfth power')
    for h in H:
        for a in range(256):
            base = (a, h, {}, 0)
            check(run('x', 16, base) == base, ('R0 order bound', a, h))
            check(run('xxy', 24, base) == base, ('mixed order bound', a, h))
    print('Order bounds passed at all 15,360 base vertices. Both half-powers move the origin.')
    # Each linear part h sends the basic translation to h under
    # conjugation. Build words for pure translations on all 256 matrices.
    words = {I: ''}
    queue = [I]
    for h in queue:
        for j in (1, 2):
            k = mm(h, STEPS[j])
            if k not in words:
                queue.append(k)
                words[k] = words[h] + 'xyz'[j]
    check(len(words) == len(H), 'linear part generation')
    translations = {0: ''}
    queue = [0]
    for a in queue:
        for h, w in words.items():
            if a ^ h in translations:
                continue
            queue.append(a ^ h)
            translations[a ^ h] = translations[a] + w + 'x' + w[::-1].swapcase()
    check(len(translations) == 256, 'translation generation')
    count = 0
    for r, word in translations.items():
        check(run(word)[:2] == (r, I), ('wrong translation', r))
        target = 4 if det(r) in (1, 2) else 0
        count += int(target == 4)
        for base in [(0, I), (93, 47), (174, 81)]:
            for twist in ['', 'xx', 'yyy', 'zzzzz']:
                end = run(word + twist, 8, (*base, {}, 0))
                check(end == (*base, {}, target), ('determinant diagonal', r, twist, base))
    check(count == 120, 'determinant count')
    print('Eighth powers passed for all 256 translations, with four lifts at three vertices.')
    rng = Random(2049)
    for _ in range(128):
        word = ''.join(rng.choice('xyzXYZ') for _ in range(rng.randrange(1, 25)))
        vertex = (rng.randrange(256), rng.choice(H))
        bits = {(rng.choice(H), rng.randrange(3)): rng.getrandbits(256) for _ in range(8)}
        initial = (*vertex, bits, rng.randrange(8))
        image = run(word, start=initial)
        check(run(word[::-1].swapcase(), start=image) == initial, ('inverse', word))
        check(run(word, 240, initial) == initial, ('power', word))
    print('Inverse and power tests passed for 128 signed words from nonzero fiber states.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', help='word in xyzXYZ, read left to right')
    parser.add_argument('--power', type=int, default=1, help='nonnegative repetition count')
    parser.add_argument('--vertex', nargs=2, type=int, default=(0, I), metavar=('A', 'h'))
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.word is None or any(ch not in 'xyzXYZ' for ch in args.word):
        parser.error('supply a word in xyzXYZ or --self-test')
    a, h = args.vertex
    if h not in H or not 0 <= a < 256 or args.power < 0:
        parser.error('invalid vertex or negative power')
    a, h, support, s = run(args.word, args.power, (a, h, {}, 0))
    active = [[k, j, i] for (k, j), bits in sorted(support.items())
              for i in range(256) if bits >> i & 1]
    print(json.dumps({'vertex': [a, h], 'scalar': s, 'active_h_j_A': active}))


if __name__ == '__main__':
    main()
