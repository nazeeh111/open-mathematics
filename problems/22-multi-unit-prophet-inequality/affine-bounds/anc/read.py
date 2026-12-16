"""Read the packed Lean numerals directly and verify them with fractions.

The inverse transformation of the beta probability here is the ordinary
binomial sum. The generator uses the negative binomial expansion instead.
This script imports neither generator.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import re
import sys


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def unpack(bits, n):
    stream = int(bits, 16).to_bytes(n*8, 'little')
    return [int.from_bytes(stream[j:j+8], 'little') for j in range(0, 8*n, 8)]


def parse(path):
    blocks = []
    for p in sorted(path.glob('AffineData[0-9][0-9].lean')):
        text = p.read_text(encoding='utf-8')
        parts = text.split('private def block')[1:]
        require(parts, 'empty data module')
        for part in parts:
            num, _, record = part.partition(' : Data :=')
            index = int(num)
            require(index == len(blocks), 'numbering')
            data, _, claim = record.partition('theorem grid')
            top, jump, *states = data.strip()[1:-1].splitlines()
            n, R, low, high = map(int, re.findall('[0-9]+', top))
            require(0 < R and 0 < n and 0 < low <= high <= 10**6 and low < 10**6,
                    'dimensions or prices')
            bits = re.findall('0x[0-9a-f]+', '\n'.join(states))
            require(len(bits) == n+1, 'rows')
            r = re.search(r'^(\d+) : .*?d.n = (\d+) .*?d.q = (\d+) .*?d.root ≤ (\d+)',
                          claim, re.DOTALL)
            require(r and tuple(map(int, r.groups()[:3])) == (index, n, high), 'statement')
            cap = int(r.group(4))
            decode = lambda v: unpack(v, n*R+1)
            blocks.append((n+1, R, low, high, cap, decode(jump.strip().strip(',')),
                           [decode(v) for v in bits]))
    return blocks


def sample(values, x, R):
    z = max(0, R*x)
    l = int(z)
    r = z-l
    if not r:
        return values[l]
    return values[l]+r*(values[l+1]-values[l])


def endpoint(K, top, M, high, cap):
    if top == 0:
        require(high == 10**6, 'ray')
    else:
        w = F(high, 10**6)
        N = M+top
        tail = sum(comb(N, i)*w**i*(1-w)**(N-i) for i in range(top))
        require(0 <= M*tail <= cap, 'binomial probability')
        trial = w-F(1, 10**6)
        new_tail = sum(comb(N, i)*trial**i*(1-trial)**(N-i) for i in range(top))
        require(M*new_tail > cap, 'rounding the proposed cutoff down')
    if M == 2:
        require(cap <= F(141, 1000), 'second increment')
    elif M == 3:
        require(cap <= F(19766, 100000), 'third increment')
    else:
        D2 = F(K*M, K+M)
        b = (F(15265, 10**5)-F(1, 400) -
             (F(15, 1000*K*K)+F(1, 10*K*M)+F(103, 1000*M*M))*D2)
        rem = cap-F(1175, 10000*K)*D2
        require(b > 0 and max(0, rem)**2 <= b*b*D2, 'lower cap')


def test(blocks, entries):
    count = 0
    lowered = 0
    jumps = 0
    closed = []
    least = None
    for idx, entry in enumerate(entries):
        M, K, j, R, low, high = entry
        m, r, a, q, c, g, U = blocks[idx]
        require((m, r, a, q) == (M, R, low, high), 'header')
        if not closed or M != closed[-1][0]:
            require(M == (closed[-1][0]+1 if closed else 2) and
                    (not closed or closed[-1][1] == 0), 'budget transition')
            require(K == (1 if M == 2 else 2 if M == 3 else 4), 'start')
        else:
            require(closed[-1][1] > 0 and K == closed[-1][1]+1, 'interval transition')
        require(j == 0 or j >= K, 'upper capacity')
        closed.append((M, j))
        endpoint(K, j, M, high, F(c, 10**12))
        p, u = F(low, 10**6), F(high, 10**6)
        for i, raw in enumerate(g):
            x = F(i, R)
            G = F(raw, 10**9)
            v, w = (1-p)*G, u*G
            X, Y = x-v, x-1+p*G
            require(0 <= G <= 1, 'jump range')
            if G < 1:
                require(X > 0 and Y >= 0 and
                        (X/M)**M <= (Y/(M-1))**(M-1), 'tangent bound')
            require(10**12*x <= U[0][i], 'terminal')
            jumps += 1
            for b in range(1, M):
                lhs = w*sample(U[b], x-v, R)+v*sample(U[b-1], x-1+w, R)
                require(lhs <= (w+v)*U[b][i], 'affine comparison')
                require(sample(U[b-1], x-1, R) <= U[b][i], 'constant comparison')
                if U[b][i] > U[b-1][max(0, i-R)]:
                    U[b][i] -= 1
                    new = w*sample(U[b], x-v, R)+v*sample(U[b-1], x-1+w, R)
                    require(new > (w+v)*U[b][i], 'lowering the proposed height')
                    U[b][i] += 1
                    lowered += 1
                count += 1
        require(U[-1][-1] <= c, 'root')
        gap = (c-U[-1][-1], idx)
        least = gap if least is None else min(least, gap)
    require(closed[-1] == (12, 0), 'last ray')
    require(len(blocks) == len(entries) == 93 and count == 117501, 'counts')
    print('Verified packed grids', len(blocks))
    print('Finite capacity intervals', sum(j > 0 for _, j in closed))
    print('Unbounded capacity intervals', sum(j == 0 for _, j in closed))
    print('Jump and terminal checks', jumps)
    print('Paired affine tests and baseline tests', count, 'each')
    print('Rejected lower prices', sum(j > 0 for _, j in closed))
    print('Rejected lower heights', lowered)
    print('Least root slack in trillionths', least[0], 'at grid', least[1])


def controls():
    # With all jump tests omitted, use G=0 and upper samples
    # max(x-b,0). Baseline passes on every row. The local inequality
    # fails at an actual pair of children, already with M=2.
    w = F(1, 2)
    f = w*w/4
    y = (w+1+f)/2
    require(y == F(25, 32) and max(0, y-1) == 0 and
            (max(0, w-1)+f)/2 == F(1, 32), 'unguarded jump')
    print('Zero-jump shortcut rejected with exact deficit 1/32')


if __name__ == '__main__':
    here = Path(__file__).resolve().parent
    if len(sys.argv) > 2:
        raise SystemExit('Supply a directory containing the numbered Lean modules')
    source = Path(sys.argv[1]) if len(sys.argv) == 2 else here/'lean/Prophet58'
    rows = [tuple(map(int, x.split())) for x in (here/'plan.txt').read_text().splitlines()]
    test(parse(source), rows)
    controls()
