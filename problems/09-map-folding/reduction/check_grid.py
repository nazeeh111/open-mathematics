"""Compare complete words from the tabulated Lean compiler with Python.

The Python compiler normally drops unused variables. Here give it exactly
the 3*clause_count slots and first-occurrence numbering of Source.rename.
"""

from itertools import product
from pathlib import Path
import sys

from reduce_map import Formula, Map, Strip
from verify import check_map, check_strip


CASES = [
    ('', True),
    ('1 -2 3', True),
    ('1 1 1 -1 -1 -1', False),
    (f'-0 {2**128+7} -{2**128+7}', True),
]


def translate(line):
    if not line:
        return Map(Strip((), ((set(), set()),))), [0]
    labels = line.split()
    slots = {}
    signed = []
    for i, word in enumerate(labels, 1):
        slot = slots.setdefault(abs(int(word)), i)
        signed.append(-slot if word.startswith('-') else slot)
    # Allocate all slots first. Then install the triples in those slots.
    blank = [[i, i+1, i+2] for i in range(1, len(labels)+1, 3)]
    source = Formula(blank)
    source.clauses = [signed[i:i+3] for i in range(0, len(labels), 3)]
    grid = Map(source.reduce(reserve=True))
    for bits in product((False, True), repeat=len(slots)):
        truth = {v for v, b in zip(slots.values(), bits) if b}
        if all(any((abs(a) in truth) == (a > 0) for a in c) for c in source.clauses):
            return grid, source.witness(truth)
    return grid, None


def check(lines):
    assert len(lines) == len(CASES)
    for (line, satisfiable), result in zip(CASES, lines):
        grid, witness = translate(line)
        expected = grid.labels()
        assert len(result) == 5 * grid.n - 3 and set(result) <= set('01')
        assert result == expected
        assert (witness is not None) == satisfiable
        if witness is not None:
            check_strip(grid.strip, witness)
            check_map(result, grid.lift(witness))
        print('Checked', len(result), 'physical labels for', repr(line),
              'including the full fold.' if witness is not None else '(contradictory units).')


def pack(line, padding=0):
    tokens = line.split()
    width = max((abs(int(x)).bit_length() for x in tokens), default=0) + padding
    records = []
    for x in tokens:
        sign = '0' if x.startswith('-') else '1'
        name = abs(int(x))
        records.append(sign + ''.join(str((name >> i) & 1) for i in range(width)))
    return '1' * width + '0' + ''.join(records)


def binary_cases():
    # The first four outputs can also be compared to the decimal CLI.
    for line, _ in CASES:
        yield pack(line), line
    yield pack('', 4), ''
    yield pack('1 -2 3', 5), '1 -2 3'
    yield pack('0 -0 0'), '0 -0 0'
    # No first zero, partial record, or a nonmultiple of three records.
    for s in ('', '1', '1111', '00', '000', '100', '101010', '11000000000'):
        yield s, None


def check_binary(lines, decimal):
    samples = list(binary_cases())
    assert len(lines) == len(samples) and len(decimal) == len(CASES)
    assert lines[:len(CASES)] == decimal
    expected = dict(zip((s for s, _ in CASES), decimal))
    invalid = 0
    total = 0
    for (word, line), result in zip(samples, lines):
        d = word.find('0')
        syntax = d >= 0 and len(word) % (d + 1) == 0 and (len(word) // (d+1) - 1) % 3 == 0
        assert syntax == (line is not None)
        if not syntax:
            assert result == '001010000111101000010000110'  # physical fixture zero
            invalid += 1
        elif line in expected:
            assert result == expected[line]
        else:
            grid, witness = translate(line)
            assert result == grid.labels()
            check_map(result, grid.lift(witness))
        total += len(result)
    print('Checked', len(lines), 'binary inputs, including', invalid,
          'syntax errors and', total, 'output labels.')


def read(path):
    return Path(path).read_text(encoding='ascii').splitlines()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    if sys.argv[1:] == ['--triples']:
        for line, _ in CASES:
            print(line)
    elif sys.argv[1:] == ['--bits']:
        for word, _ in binary_cases():
            print(word)
    elif len(sys.argv) == 4 and sys.argv[1] == '--check-bits':
        check_binary(read(sys.argv[2]), read(sys.argv[3]))
    elif len(sys.argv) == 2:
        check(read(sys.argv[1]))
    else:
        raise SystemExit('expected --triples, --bits, --check-bits BINARY DECIMAL, or an output file')
