"""Two sample-only transcripts and an exact independent recount."""
from fractions import Fraction
from random import Random
from pathlib import Path
import json
import sys

from by_rank import examples
from sampling import check

CASES = {
    64: (8192, ((7, 24), (5, 12, 59), (1, 10, 45, 54))),
    96: (4096, ((3, 40), (17, 42, 6), (13, 8, 92), (57, 81, 67, 36))),
}


def recount(tree, n, sets):
    """Enumerate only the union of the two supports. Count all other bits by weight."""
    relevant = {j for part in sets for j in part}
    todo = [(tree, frozenset())]
    while todo:
        t, past = todo.pop()
        if type(t) is bool:
            continue
        i, lo, hi = t
        k = i.bit_length()-1
        check(i == 2**k and 0 <= k < n and k not in past, 'bad output')
        relevant.add(k)
        todo.extend(((lo, past | {k}), (hi, past | {k})))
    errors = 0
    for v in range(1 << len(relevant)):
        x = {j for a, j in enumerate(sorted(relevant)) if v >> a & 1}
        label = any(set(part) <= x for part in sets)
        node = tree
        while type(node) is not bool:
            i, lo, hi = node
            node = hi if i.bit_length()-1 in x else lo
        errors += int(node != label)
    return dict(tested_on=sorted(relevant), errors=errors, assignments=1 << len(relevant),
                error=str(Fraction(errors, 1 << len(relevant))))


def train(n):
    count, sets = CASES[n]
    masks = [sum(1 << j for j in part) for part in sets]
    rng = Random(23)
    calls = 0

    def draw():
        nonlocal calls
        calls += 1
        check(calls <= count+512, 'this example must finish at validation')
        x = rng.getrandbits(n)
        return x, any(x & u == u for u in masks)

    t, log = examples(n, len(sets), Fraction(1, 8), draw, count)
    check(log['accepted'] == 'validation' and calls == count+512, 'example calls')
    return dict(bits=n, target=sets, tree=t, **log, audit=recount(t, n, sets))


def report(obj):
    print(json.dumps(obj, separators=(',', ':'), sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 1:
        report([train(n) for n in CASES])
    elif sys.argv[1:] == ['check']:
        records = json.loads(Path(__file__).with_suffix('.json').read_text())
        check([r['bits'] for r in records] == list(CASES), 'examples')
        for row in records:
            n = row['bits']
            count, sets = CASES[n]
            check(tuple(map(tuple, row['target'])) == sets and row['training'] == count,
                  'unrecognized configuration')
            check(row['audit'] == recount(row['tree'], n, sets), 'wrong recount')
            check(Fraction(row['audit']['error']) <= Fraction(1, 8), 'error')
            report({k: v for k, v in row.items() if k not in ('tree', 'target')})
    else:
        raise SystemExit('use no arguments to train, check to audit')
