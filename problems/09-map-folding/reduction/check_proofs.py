"""Replay all 29 comparison proofs, without invoking a SAT solver.

Negative literals reverse comparisons. Each block of proofs.gz contains
a DIMACS file, then an LRAT trace using positive RUP hints only. An
optional --emit directory receives the DIMACS, LRAT and Lean inputs.
"""

import argparse
import gzip
from itertools import combinations, pairwise
from pathlib import Path

from local import cases, literal, triangle


def encode(pairs):
    return tuple(literal(a, b) for a, b in pairs)


def basis(f):
    """Non-triangle clauses, with reasons for an independent proof in Lean."""
    rules = {}
    for i, (a, b, _) in enumerate(f.edges):
        rules[encode([(a, b)])] = ('E', i)
    for i, ab in enumerate(ab for w in f.require for ab in pairwise(w)):
        rules[encode([ab])] = ('P', i)
    for i, chain in enumerate(f.forbid):
        rules[encode((b, a) for a, b in pairwise(chain))] = ('F', i)
    for i, (a, b, p) in enumerate(f.edges):
        for j, (c, d, q) in enumerate(f.edges):
            if i != j and p == q:
                rules[encode(((c, a), (b, c), (d, b)))] = ('C', i, j)
    assert set(rules) == {encode(c) for c in f.clauses()}
    return rules


def check_trace(clauses, steps, pairs):
    """Negate each proposed clause and replay its ordered unit propagations."""
    db = [None] + list(clauses)  # DIMACS clauses are numbered from one
    for goal, hints in steps:
        assert all(l in pairs for l in goal) and hints
        false = set(goal)
        assert all(-l not in false for l in goal)
        for j, hint in enumerate(hints):
            assert 0 < hint < len(db)
            available = [l for l in db[hint] if l not in false]
            if j + 1 == len(hints):
                assert not available  # contradiction
            else:
                unit, = available
                false.add(-unit)
        db.append(goal)
    assert steps and not db[-1]


def parse(lines):
    name, header, *rows = lines.splitlines()
    p, cnf, size, m = header.split()
    assert (p, cnf) == ('p', 'cnf')
    m = int(m)
    clauses, steps = [], []
    for i, row in enumerate(rows, 1):
        ns = tuple(map(int, row.split()))
        assert ns[-1] == 0
        if i <= m:
            clauses.append(ns[:-1])
        else:
            assert ns[0] == i
            j = ns.index(0)
            steps.append((ns[1:j], ns[j+1:-1]))
    assert len(clauses) == m
    return name, int(size), clauses, steps


def check_case(f, data, emit):
    name, size, clauses, steps = parse(data)
    assert name == f.name and size == f.n * (f.n - 1) // 2 and f.n < 1024
    pairs = {literal(a, b): (a, b) for a in range(f.n) for b in range(f.n) if a != b}
    fixed = basis(f)
    script = []

    def record(row, rule, args):
        codes = [1024 * pairs[l][0] + pairs[l][1] + 1 for l in row]
        script.append(' '.join(map(str, (rule, *codes, 0, *args))))

    for row in clauses:
        if row in fixed:
            rule, *args = fixed[row]
        else:
            # Either orientation of a triangle of three distinct cells.
            (a, b), (_, c), _ = [pairs[l] for l in row]
            assert len({a, b, c}) == 3 and row == encode(triangle(a, b, c))
            rule, args = 'T', [a, b, c]
        record(row, rule, args)
    check_trace(clauses, steps, pairs)
    for row, hints in steps:
        record(row, 'L', hints)
    if emit:
        emit.mkdir(parents=True, exist_ok=True)
        text = data.splitlines()[1:]
        m = len(clauses) + 1
        for ext, lines in [('cnf', text[:m]), ('lrat', text[m:]), ('ord', script)]:
            (emit / (name + '.' + ext)).write_text('\n'.join(lines) + '\n', encoding='ascii')
    return len(clauses), len(steps), sum(len(h) for _, h in steps)


def main():
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', type=Path)
    parser.add_argument('--proofs', type=Path, default=Path(__file__).with_name('proofs.gz'))
    args = parser.parse_args()
    with gzip.open(args.proofs, 'rt', encoding='ascii') as fin:
        start, *records = fin.read().split('c proof ')
    assert not start
    results = []
    print('window  cells  clauses  derived  hints')
    for f, data in zip(cases(), records, strict=True):
        result = check_case(f, data, args.emit)
        print(f'{f.name:10} {f.n:3}', *result, flush=True)
        results.append(result)
    print('Verified', len(results), 'refutations. Totals:', *map(sum, zip(*results)))


if __name__ == '__main__':
    main()
