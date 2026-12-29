"""Independent input checks and exact comparison with the six-layer traces."""
from collections import Counter
from functools import cache
from pathlib import Path
import subprocess
import sys

from endings import profiles, require

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / 'five'))
import cases
import openings

DEPTHS = {8: 6, 10: 7, 11: 8, 12: 8, 13: 9, 18: 11}


def reference(n):
    file = BASE / f'networks/{n}.txt'
    rows = []
    for line in file.read_text(encoding='ascii').splitlines():
        pairs = [tuple(int(i)-1 for i in p.split(',')) for p in line.split()]
        require(all(0 <= a < b < n for a, b in pairs), 'invalid reference pair')
        rows.append(cases.encode(pairs, n))
    require(len(rows) == DEPTHS[n], 'reference depth')
    if n == 18:
        require(sum(len(decode(n, row)) for row in rows) == 78, 'wrong reference')
    return rows


def decode(n, code):
    require(isinstance(code, str) and len(code) == n, "wrong matching length")
    a = [ord(c) - 65 for c in code]
    require(all(0 <= j < n and a[j] == i for i, j in enumerate(a)), "not a matching")
    return [(i, j) for i, j in enumerate(a) if i < j]


def truth_table(n, rows):
    # The bit in position x of column i is the value on wire i for input x.
    width = 1 << n
    columns = []
    for i in range(n):
        step = 1 << i
        value = ((1 << step) - 1) << step
        length = 2 * step
        while length < width:
            value |= value << length
            length *= 2
        columns.append(value)
    active = []
    for code in rows:
        row = []
        for i, j in decode(n, code):
            x, y = columns[i], columns[j]
            if x & ~y:
                row.append((i, j))
            columns[i], columns[j] = x & y, x | y
        active.append(row)
    require(all(not (x & ~y) for x, y in zip(columns, columns[1:])), "failed sorter")
    return active


def image(n, prefix):
    words = set(range(1 << n))
    for code in prefix:
        for i, j in decode(n, code):
            a, b = 1 << i, 1 << j
            words = {x ^ (a | b) if x & a and not x & b else x for x in words}
    return sorted(words)


def contexts(n, words):
    # Count B outputs independently with whole columns, including idles.
    col = [sum(1 << p for p, x in enumerate(words) if x >> i & 1) for i in range(n)]
    levels = [0] * (n + 1)
    for p, x in enumerate(words):
        levels[n - x.bit_count()] |= 1 << p

    def fits(c):
        return sum(0 < (c & k) < k for k in levels) <= 15

    options = [{i: col[i]} for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if col[i] & ~col[j]:
                options[i][j] = col[i] & col[j]
                options[j][i] = col[i] | col[j]
    total = 0
    for i in range(n):
        for p, x in options[i].items():
            total += fits(x)
            for j in range(i + 1, n):
                for q, y in options[j].items():
                    if {i, p} & {j, q} or not (x & ~y):
                        continue
                    if fits(x & y) and fits(x | y):
                        total += 2
    return total


def maximal(bits):
    # All maximal independent subsets of a union of paths.
    chosen = bits
    while True:
        if not (chosen & (chosen >> 1)):
            if bits & ~(chosen | chosen << 1 | chosen >> 1) == 0:
                yield chosen
        if chosen == 0:
            return
        chosen = (chosen - 1) & bits



@cache
def full_profiles(n):
    return {(f, v) for f in maximal((1 << n)-2) for v in maximal(((1 << n)-2) ^ f)}


@cache
def narrow_profiles(n):
    return profiles(n)


def check_profiles(program):
    output = subprocess.check_output([program, '--profiles'], text=True).splitlines()
    actual = {tuple(map(int, line.split())) for line in output}
    expected = {(n, f, v) for n in range(2, 19) for f, v in narrow_profiles(n)}
    require(actual == expected and len(actual) == len(output), 'profiles disagree')
    print('Checked all', len(actual), 'profiles through width 18', flush=True)


def shape_counts(n, active, independent):
    last = cross = 0
    if active:
        for i, j in active[-1]:
            require(j == i + 1, 'unexpected final pair')
            last |= 1 << j
        for i, j in active[-2]:
            for k in range(i+1, j+1):
                cross |= 1 << k
    shapes = full_profiles(n) if independent else narrow_profiles(n)
    trace = sum(1 for f, v in shapes if active and not (last & ~f or cross & ~(f | v)))
    require(not active or trace, 'missing positive control')
    return len(shapes), trace


def plan():
    tests = {}
    for n in DEPTHS:
        rows = reference(n)
        tests[f'keep{n}'] = (n, rows[:-6], rows[-6:])
        if n in (10, 11, 12, 18):
            if n == 18:
                opening = rows[:4]
            elif n == 10:
                opening = []
            else:
                opening = [cases.encode(cases.first(n), n)]
            tests[f'omit{n}'] = (n, opening, [])
    print('Odd widths, all matchings, extended matchings, representatives', flush=True)
    openings.small()
    check = cases.catalogue(13)
    independent, totals = openings.audit([s for s, _, _ in check], 13)
    require(independent == [(s, m) for s, m, _ in check], 'orbit lengths')
    require(sum(k for s, m, k in check) == openings.full(13) == 568504, 'raw count')
    require(sum(totals.values()) == 113008 and len(check) == 134, 'orbit coverage')
    print(13, openings.full(13), sum(totals.values()), len(check), flush=True)
    first = cases.encode(cases.first(13), 13)
    for code, _, _ in check:
        tests[code] = (13, [first, code], [])
    return tests


def expected_text(record, independent):
    n, size, shapes, batches, verdict = record
    if independent:
        lines = [f'width {n} size {size} shapes {shapes}']
        for b, trace, *rounds in batches:
            lines.append(f'start {b} {trace}')
            for j, (records, alive, count) in enumerate(rounds):
                phase = 'queried' if j % 2 else 'checked'
                lines.append(f'classes {alive} sources {count} {phase} {records}')
    else:
        (batch,) = batches
        b, trace, *rounds = batch
        lines = [f'n {n} words {size} shapes {shapes} B outputs {b} trace {trace}']
        for j, (records, alive, count) in enumerate(rounds):
            phase = 'require' if j % 2 else 'collect'
            lines.append(f'  {j//2+1} {phase} records {records} live shapes {alive} '
                         f'labelled outputs {count}')
    return lines + [verdict]


def check_run(name, case, books, programs):
    n, prefix, witness = case
    words = image(n, prefix)
    count = contexts(n, words)
    pins = truth_table(n, prefix + witness) if witness else []
    text = ' '.join([str(n)] + prefix + (['|'] + witness if witness else []))
    for engine, program in programs.items():
        independent = engine == 'audit'
        record = books[engine][name]
        m, size, shapes, batches, verdict = record
        expected, traced = shape_counts(n, pins, independent)
        require((n, len(words), expected) == (m, size, shapes), 'profile header')
        block = 128 if independent else 320
        require(len(batches) == (shapes+block-1)//block, 'profile batch count')
        require(all(a[0] == count for a in batches), 'source count')
        require(sum(a[1] for a in batches) == traced, 'witness trace count')
        require(all(len(a) > 2 for a in batches), 'missing scan')
        closed = all(a[-1][1:] == [0, 0] for a in batches)
        require(closed == (not witness), 'unfinished exclusion or missing control')
        require(verdict == ('open' if witness else 'excluded'), 'verdict')
        args = [program] + (['--rounds', '1'] if witness else [])
        result = subprocess.run(args, input=text+'\n', text=True, check=True,
                                stdout=subprocess.PIPE)
        require(result.stdout.splitlines() == expected_text(record, independent),
                f'changed trace for {engine} on {name}')
    if not name.isupper():
        if witness:
            print(f'Width {n} retained the verified ending on {1<<n:,} inputs', flush=True)
        else:
            print(f'Width {n} excluded six layers after {len(prefix)} fixed', flush=True)


def verify_cases(tests, books):
    for name, book in books.items():
        require(set(book) == set(tests), 'wrong case coverage')
        cases13 = [v for k, v in book.items() if k.isupper()]
        totals = Counter(len(b[3][0])-2 for b in cases13)
        sources = sum(b[3][0][0] for b in cases13)
        scans = sum(b[3][0][2][0] for b in cases13)
        require(sources == 1714550 and scans == 1051931254, 'wrong volume')
        print(f'{name} has {len(cases13)} width-13 cases. Scans per case {dict(totals)}',
              flush=True)
