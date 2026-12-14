"""Implement a three-row projection of a CNF with designated input variables.

By default, replay the finite and physical checks. To print a map, use
--pins '{"1":0,"2":1}' with a JSON list of signed triples on stdin.
The sign of an integer specifies polarity. There is no name zero.
"""

import argparse
from collections import Counter
from itertools import product
import json
import re
from pathlib import Path
import sys

from blocks import BLOCKS
from local import directed
from reduce_map import Formula, Map, Strip
from verify import check_map, check_strip, exposed


WORDS = ('+---++++-', '++--+-++-')
RANKS = ((0, 9, 4, 5, 6, 3, 2, 7, 8, 1),
         (0, 1, 4, 3, 2, 9, 6, 7, 8, 5))


def project(formula, pins):
    """Leave the comparisons, widths and all nondesignated blocks intact."""
    strip = formula.reduce(reserve=True)
    signs = list(strip.forward)
    for name, value in pins.items():
        if (type(name) is not int or name not in formula.base or
                type(value) not in (int, bool) or value not in (0, 1)):
            raise ValueError('expected a variable in the formula and a binary value')
        b = formula.base[name]
        signs[b:b+9] = [c == '+' for c in WORDS[value]]
    return Strip(tuple(signs), strip.tests)


def witness(formula, pins, true):
    if any((name in true) != bool(value) for name, value in pins.items()):
        raise ValueError('assignment disagrees with a designated bit')
    order = formula.witness(true)
    replacements = {}
    for name, value in pins.items():
        base = formula.base[name]
        first = base + (1 if value else 3)
        for i in range(4):
            replacements[first+i] = first+(i+2) % 4
    return [replacements.get(x, x) for x in order]


def decode(formula, pins, order):
    """Decode any valid strip order, taking designated bits from the input.

    When both signals are above the threshold no clause depends on
    that variable for its witness. Only a free variable may default to
    false in that case.
    """
    check_strip(project(formula, pins), order)
    result = formula.decode(order).difference(pins)
    result.update(name for name, bit in pins.items() if bit)
    if not sat(formula.clauses, result):
        raise ValueError('decoded assignment failed a clause')
    return result


def cut_pair(formula, name):
    t, ell = len(formula.variables), len(formula.clauses)
    w = 28 + 30*(3*t + ell + 1)
    b = (formula.base[name]//10) * (10*w-26)
    return b + 2*w-7, b + 6*w-17


def positions(n, c):
    assert 0 <= c < n-1 and c % 2 == 1
    return (2*c, 2*n-1+2*c, 4*n-2+c)


def admissible(word):
    """Test every 2 by 2 square using just the physical bits."""
    n = (len(word)+3)//5
    assert n > 0 and len(word) == 5*n-3 and set(word) <= set('01')
    east = [word[:2*n-2:2], word[2*n-1:4*n-3:2], word[4*n-2:]]
    down = [word[r*(2*n-1)+1:(r+1)*(2*n-1)-1:2] + word[(r+1)*(2*n-1)-1]
            for r in range(2)]
    for r in range(2):
        assert len(east[r]) == len(east[r+1]) == n-1 and len(down[r]) == n
        for a, b, c, d in zip(east[r], east[r+1], down[r], down[r][1:]):
            assert (a == b) != (c == d)
    return tuple(x.count('0') for x in east)


def parity_tables():
    def odd(h, a, b):
        assert all(((h >> r) ^ (h >> (r+1)) ^ (a >> r) ^ (b >> r)) & 1
                   for r in (0, 1))
    for key, (east, down) in BLOCKS.items():
        assert len(east)+1 == len(down)
        for j, h in enumerate(east):
            odd(int(h), int(down[j]), int(down[j+1]))
    for left, right in ('Gg', 'gG', 'GX', 'GY', 'GZ', 'Xg', 'Yg', 'Zg'):
        odd(7, int(BLOCKS[left][1][-1]), int(BLOCKS[right][1][0]))
    for end in (0, 3):
        for join in (2, 5):
            odd(join, end, end)


def check_tex(path):
    text = Path(path).read_text(encoding='ascii')
    table = text.split(r'\label{prescribe}', 1)[1].split(r'\end{array}', 1)[0]
    rows = [line for line in table.splitlines() if re.match(r'^\s*[01]\s*&', line)]
    assert len(rows) == 2
    assert '(0,9,6,7,8,1,4,3,2,5)' in text.split(r'\label{prescribe}', 1)[1].split(
        r'\end{proof}', 1)[0]
    for i, line in enumerate(rows):
        b, signs, lo, hi = line.strip().removesuffix(r'\\').split('&')
        assert int(b) == i
        assert ''.join(re.findall(r'[+-]', signs)) == WORDS[i]
        assert tuple(map(int, lo.split(','))) == RANKS[i][:6]
        assert tuple(map(int, hi.split(','))) == RANKS[i][6:]


def test_local():
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from strip_join import orders

    count = [0, 0]
    both_high = [0, 0]
    inputs = [Strip(tuple(c == '+' for c in word), (({0}, set(range(1, 10))),))
              for word in WORDS]
    for b, order in enumerate(RANKS):
        check_strip(inputs[b], order)
        assert order.index(9) < 6 <= order.index(7)
        assert order.index(1 if b else 5) < 6
        assert order.index(5 if b else 1) > order.index(7)
        edges = [directed(i, i+1, i % 2, f) for i, f in enumerate(inputs[b].forward)]
        exposed(order, edges, [0, 9], 1)
        assert all((order.index(i) < 6) == (order.index(i+1) < 6) for i in (1, 3, 5, 7))

    seen = 0
    for order in orders(1, 10):
        seen += 1
        if order[0] != 0:
            continue
        arrows = tuple(order.index(i) < order.index(i+1) for i in range(9))
        for b, strip in enumerate(inputs):
            if arrows == strip.forward:
                check_strip(strip, order)
                assert order.index(7) < order.index(5 if b else 1)
                count[b] += 1
                both_high[b] += order.index(7) < min(order.index(1), order.index(5))
    assert seen == 14060 and count == [9, 9] and both_high[1] == 4
    print('Orders with both signals above the threshold', *both_high)
    print('Tested', seen, 'strip orders. Admissible local counts for bits 0 and 1', *count)


def sat(clauses, true):
    return all(any((abs(x) in true) == (x > 0) for x in clause) for clause in clauses)


def test_physical():
    # The third variable must be the negation of both input variables.
    f = Formula([(1, 3, 3), (-1, -3, -3), (2, 3, 3), (-2, -3, -3)])
    reference = None
    accepted = []
    changes = Counter()
    for bits in product((0, 1), repeat=2):
        pins = dict(zip((1, 2), bits))
        m = Map(project(f, pins))
        word = m.labels()
        counts = admissible(word)
        if reference is None:
            reference = word
            mountains = counts
        assert len(reference) == len(word) and counts == mountains
        varying = set()
        for name, bit in pins.items():
            a, b = cut_pair(f, name)
            j = f.base[name]
            assert (a, b) == (m.bases[j+2]-1, m.bases[j+6]-1)
            for c, value in ((a, bit), (b, 1-bit)):
                idx = positions(m.n, c)
                assert all(int(word[i]) == value for i in idx)
                if bit:
                    varying.update(idx)
        actual = {j for j, (a, b) in enumerate(zip(reference, word)) if a != b}
        assert actual == varying and len(actual) == 6*sum(bits)
        changes.update(actual)
        for other in (0, 1):
            true = {i+1 for i, bit in enumerate(bits+(other,)) if bit}
            if sat(f.clauses, true):
                order = witness(f, pins, true)
                check_strip(m.strip, order)
                stack = m.lift(order)
                check_map(word, stack)
                assert m.read(stack) == order
                assert decode(f, pins, m.read(stack)) == true
                accepted.append(bits)
    assert accepted == [(0, 0), (1, 1)]
    assert len(changes) == 12 and set(changes.values()) == {2}
    print('Two-bit equality example, width', m.n, 'word length', len(reference),
          'solutions checked for', accepted)


def test_two_high_signals():
    # The second variable satisfies the clause. The first has both
    # signals above its threshold and must still agree with the pin.
    f = Formula([(1, 2, 2)])
    pins = {1: 1}
    m = Map(project(f, pins))
    order = [20, 0, 9, 10, 13, 12, 11, 14, 19, 26, 33, 32, 27, 16, 17, 18, 15,
             6, 7, 8, 1, 4, 3, 2, 5, 30, 29, 28, 31, 34, 25, 22, 23, 24, 21]
    assert [i for i in order if i < 10] == [0, 9, 6, 7, 8, 1, 4, 3, 2, 5]
    assert order.index(7) < min(order.index(1), order.index(5))
    check_strip(m.strip, order)
    stack = m.lift(order)
    assert m.n == 9292 and len(stack) == 27876
    check_map(m.labels(), stack)
    recovered = m.read(stack)
    assert recovered == order and f.decode(recovered) == {2}
    assert decode(f, pins, recovered) == {1, 2}
    try:
        decode(f, {1: 0}, recovered)
    except ValueError:
        pass
    else:
        raise AssertionError('wrong input bit accepted')
    print('Decoded a non-template fold at width', m.n, 'with both signals high')


def test_bank():
    tests = 0
    for clause in product((-2, -1, 1, 2), repeat=3):
        f = Formula([clause, (1, -1, 2)])
        for values in product((None, 0, 1), repeat=2):
            pins = {j+1: b for j, b in enumerate(values) if b is not None}
            strip = project(f, pins)
            for setting in product((0, 1), repeat=2):
                true = {i+1 for i, bit in enumerate(setting) if bit}
                if any(setting[j-1] != b for j, b in pins.items()) or not sat(f.clauses, true):
                    continue
                order = witness(f, pins, true)
                check_strip(strip, order)
                assert decode(f, pins, order) == true
                tests += 1
    assert tests == 896
    print('Verified', tests, 'strip orders with assigned and free variables')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex', help='compare the printed block table with both templates')
    parser.add_argument('--pins', type=json.loads, help='object from variable names to bits')
    args = parser.parse_args()
    if args.tex:
        check_tex(args.tex)
    if args.pins is None:
        test_local()
        parity_tables()
        test_bank()
        test_physical()
        test_two_high_signals()
    else:
        f = Formula(json.load(sys.stdin))
        pins = {int(k): v for k, v in args.pins.items()}
        print(Map(project(f, pins)).labels())


if __name__ == '__main__':
    main()
