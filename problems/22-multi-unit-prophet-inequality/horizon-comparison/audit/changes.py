"""Compare the two versions of the second calculation, independently of check.py."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep assertions enabled")

HERE = Path(__file__).resolve().parents[1]
COSTS = HERE.parent / 'uniform-lower-bound'
S = 1 << 46
U = 1 << 140


def low(k, m):
    return F(isqrt(k*m*U*U//(k+m)), U)


def allowance(k, m, base):
    a = k*m*(k+m)
    b = base*a - 1500*m*m - 10000*k*m - 10300*k*k
    assert b > 0
    return low(k, m)*F(b, 100000*a) + F(11750*m, 100000*(k+m))


def main():
    current = HERE/'verified/second-rows.txt'
    with (COSTS/'anc/rectangles.txt').open() as plans, current.open() as new, \
            (COSTS/'verified/second-rows.txt').open() as old:
        changes = []
        results = []
        for i, (plan, previous, actual) in enumerate(zip(plans, old, new, strict=True), 1):
            k, K, m, M = map(int, plan.split()[:4])
            j, c, z, f = map(int, previous.split())
            t, a, y, g = map(int, actual.split())
            assert t == j == i and c == a and f == g and min(z, f) >= 0
            assert 0 <= y-z <= 4*(1 << 17) and (y-z) % (1 << 17) == 0
            assert c > y+f and F(c, S) <= allowance(k, m, 15250)
            slack = allowance(k, m, 15015) - F(y+f, S)
            assert slack >= 0, i
            bound = F(1, 400) + slack/(low(K, M)+F(1, U))
            results.append((bound, i))
            if y > z:
                changes.append((i, k, K, m, M, z, y, (y-z) >> 17, bound))
    assert len(results) == 21118 and len(changes) == 323
    lines = ['line\tk_first\tk_last\tM_first\tM_last\told\tnew\tunits_2^-29\tfloor_gap_billionths']
    for row in changes:
        lines.append('\t'.join(map(str, (*row[:-1], row[-1]*10**9//1))))
    assert (HERE/'verified/changed.tsv').read_text() == '\n'.join(lines)+'\n'
    print(len(results), 'plans and', len(changes), 'changed bounds')
    for label, (bound, row) in zip(('all', 'changed'), (min(results), min(
            (entry[-1], entry[0]) for entry in changes))):
        print(label, 'least lower bound in trillionths', bound*10**12//1, 'row', row)
    print('Corrected calculation SHA256', sha256(current.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
