"""Check or repeat the two graph searches for length 333.

The two sign programs do not use the result file. By default this script
only reconstructs and checks the recorded pairs. Run with --full for an
exhaustive comparison, or --jobs to check specific rectangles.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import isqrt
from struct import pack, unpack
import json

from cosines import table
from profiles import column, digest, encode, here, verify
from runtime import run, cache

if not __debug__:
    raise SystemExit("Enable assertions.")

FULL = (1 << 333) - 1
MODULUS = (1 << (333*16)) - 1
DIGITS = bytes.maketrans(b'01', b'\0\1')
TRIPLES = {s: [v for v in product((-1, 1), repeat=3) if sum(v) == s]
           for s in (-3, -1, 1, 3)}


def signs(mask):
    assert 0 <= mask <= FULL and mask.bit_count() == 166
    return [1-2*((mask >> i) & 1) for i in range(333)]


def all_lags(p, q):
    # Pack positive supports in base 2^16. The reverse has a one-place
    # displacement. Multiplication by the radix corrects it modulo R^333-1.
    total = 0
    for mask in (p, q):
        assert 0 <= mask <= FULL and mask.bit_count() == 166
        a = bytearray(666)
        a[::2] = f'{FULL ^ mask:0333b}'.encode('ascii').translate(DIGITS)
        u = int.from_bytes(a, 'little')
        a[::2] = a[::2][::-1]
        total += u*int.from_bytes(a, 'little')
    z = ((total << 16) % MODULUS).to_bytes(666, 'little')
    coef = unpack('<333H', z)
    assert coef[0] == 334 and sum(coef) == 2*167**2
    values = [4*x-670 for x in coef]
    # Recheck every entry by counting intersections of negative supports.
    u, v = p | p << 333, q | q << 333
    assert all(c == 4*((p & (u >> s)).bit_count()+(q & (v >> s)).bit_count())-662
               for s, c in enumerate(values))
    return values


def direct(p, q):
    a, b = signs(p), signs(q)
    return [sum(a[i]*a[(i+s) % 333]+b[i]*b[(i+s) % 333] for i in range(333))
            for s in range(333)]


@lru_cache(None)
def classes(d):
    return [sum(1 << i for i in range(k, 333, d)) for k in range(d)]


def sums(bits, d):
    return [333//d-2*(v & bits).bit_count() for v in classes(d)]


@lru_cache(None)
def completions(columns, goal):
    if not columns:
        return int(goal == (0, 0, 0))
    if max(map(abs, goal)) > len(columns):
        return 0
    return sum(completions(columns[1:], tuple(i-j for i, j in zip(goal, v)))
               for v in TRIPLES[columns[0]])


def rank(p, x, phases):
    # Count earlier sign triples in the precise order of the block lists.
    sizes = []
    for t in range(3):
        cols = tuple(column(p, t, h) for h in range(12))
        left = tuple((i-s)//3 for i, s in zip(x[::3], (-1, 1, 1)))
        count = 0
        first = True
        for h, y in enumerate(cols):
            if abs(y) == 3:
                chosen = TRIPLES[y][0]
            else:
                k = phases[t, h]
                chosen = tuple(-y if r == k else y for r in range(3))
                if t == 1 and first:
                    assert k == 0
                elif t:
                    count = count*3 + TRIPLES[y].index(chosen)
                first = False
            if not t:
                for z in TRIPLES[y]:
                    w = tuple(i-j for i, j in zip(left, z))
                    if z == chosen:
                        left = w
                        break
                    count += completions(cols[h+1:], w)
        if not t:
            assert left == (0, 0, 0)
        sizes.append(count)
    return sizes


@lru_cache(None)
def sites(g, p):
    # Each choice lists the actual negative support on nine positions.
    code = 10+111*g
    base = sum(1 << i for i in range(0, 333, 37) if i == 0 or p[i % 111] < 0)
    groups = []
    for t in range(3):
        for h in range(12):
            j = pow(2, h, 37)
            ix, = [i for i in (j, j+37, j+74) if i % 3 == t]
            s = p[ix]
            sites_by_depth = [0]*3
            for i in range(ix, 333, 111):
                orbit = {i*pow(code, r, 333) % 333 for r in range(3)}
                assert len(orbit) == 3 and all(p[y % 111] == s for y in orbit)
                sites_by_depth[(i % 9)//3] = sum(1 << y for y in orbit)
            mask = sum(sites_by_depth)
            assert mask.bit_count() == 9
            if abs(s) == 3:
                if s < 0:
                    base |= mask
            else:
                options = [w if s > 0 else w ^ mask for w in sites_by_depth]
                groups.append(((t, h), options))
    return base, groups


def decode(g, p, label):
    assert type(label) is int and label >= 0
    mask, groups = sites(g, tuple(p))
    phases = {}
    for key, choices in reversed(groups):
        label, k = divmod(label, 3)
        mask |= choices[k]
        phases[key] = k
    assert label == 0 and sums(mask, 111) == p
    return mask, phases


def recover(plan, job, a, b):
    g, j, left, right, lo, hi = job
    templates, lists = plan
    i, x, choices, lengths = lists[j]
    u, v = templates[i][4:]
    p, phases = decode(g, u, a)
    q, _ = decode(g, v, b)
    assert sums(p, 9) == x
    ids = rank(u, x, phases)
    assert all(0 <= r < n for r, n in zip(ids, lengths))
    o = sorted(range(3), key=lambda k: (lengths[k], k))
    assert left <= ids[o[0]] < right and lo <= ids[o[2]] < hi
    y = sums(q, 9)
    assert any(all((s-t) % 18 == 0 for s, t in zip(y, target)) for target in choices)
    return p, q, y in choices


def check(plan, job, index, info, labels, sample=False):
    g, j, left, right, lo, hi = job
    templ, lists = plan
    row, x, targets, lengths = lists[j]
    m = templ[row][3]
    trials = len({(y[3] % 18, y[6] % 18) for y in targets})
    visits = (right-left)*(hi-lo)*sorted(lengths)[1]
    assert len(info) == 10 and all(type(z) is int for z in info)
    assert info[:5] == [index, g, m, trials, visits]
    _, _, _, _, _, kept, fp, sq, hits, exact = info
    assert 0 <= kept <= visits and all(0 <= h < 2**64 for h in (fp, sq))
    assert len(labels) == hits and all(len(v) == 2 for v in labels)
    assert labels == sorted(labels) and len(set(map(tuple, labels))) == hits
    hist = Counter()
    best = [None, None]
    output = []
    signatures = sha256()
    for i, (a, b) in enumerate(labels):
        p, q, correct = recover(plan, job, a, b)
        c = all_lags(p, q)
        if sample and not i:
            assert c == direct(p, q)
            for mask in (p, q):
                v = signs(mask)
                assert all(v[t] == v[t*(10+111*g) % 333] for t in range(333))
        assert all((s+2) % 12 == 0 for s in c[1:])
        bad = [h for h in range(1, 333) if c[h] != -2]
        if not bad:
            assert c == direct(p, q)
            raise RuntimeError('Legendre pair', [signs(p), signs(q)])
        if correct:
            h = bad[0]
            energy = sum(((v+2)//12)**2 for v in c[1:])
            hist[h] += 1
            for k, w in enumerate(([len(bad), energy, i], [energy, len(bad), i])):
                if best[k] is None or w < best[k]:
                    best[k] = w
            output.append([a, b, h, c[h]])
        else:
            output.append([a, b, -1, 0])
        hist[0] += 1
        signatures.update(pack('<333h', *c))
    assert sum(hist.values())-hits == exact
    return [sorted([k, v] for k, v in hist.items()), best, signatures.hexdigest()], output


@lru_cache(None)
def trig():
    # The table is derived with rational error bounds.
    cut = isqrt(668*10**12)+333
    assert cut == 25846028 and (25846362-666)**2 > 668*10**12
    return str(cut)+'\n'+' '.join(map(str, table()))+'\n'


def spec(plan, job, index):
    g, j, left, right, lo, hi = job
    templates, lists = plan
    i, x, ys, lengths = lists[j]
    u, v = templates[i][4:]
    args = [index, g, *lengths, left, right, lo, hi, *x, *u, *v, len(ys),
            *(s for y in ys for s in y)]
    return ' '.join(map(str, args))+'\n'


def smoke(plan):
    data = trig()
    volume = 0
    for index, (g, j) in enumerate([(1, 0), (1, 3), (2, 21), (1, 64), (2, 130)]):
        a, b, c = sorted(plan[1][j][-1])
        right = min(c, max(1, 200000//b))
        data += spec(plan, (g, j, 0, 1, 0, right), index)
        volume += right*b
    expected = (here/'smoke.txt').read_text()
    for name, flags in [('paley_graph', ()), ('check_graph', ()), ('paley_graph', (1, 1))]:
        assert run(name, *flags, data=data) == expected
    print('Five rectangles, including unfiltered enumeration, agree on', volume, 'first words.')


def compute(plan, job, index):
    data = trig()+spec(plan, job, index)
    raw = []
    for name in ('paley_graph', 'check_graph'):
        result = run(name, data=data)
        if 'solution\n' in result:
            x, y = result.split('solution\n')[1].splitlines()[:2]
            pair = [[1 if t == '+' else -1 for t in r] for r in (x, y)]
            dst = cache/f'candidate-{name}-{index}.json'
            dst.write_bytes(encode(pair))
            assert all(len(r) == 333 and set(r) <= set('+-') for r in (x, y))
            a, b = [sum(1 << i for i, v in enumerate(r) if v == -1) for r in pair]
            assert direct(a, b) == all_lags(a, b) == [666]+[-2]*332
            raise RuntimeError('Legendre pair saved', dst)
        *lines, final = result.splitlines()
        tag, *values = final.split()
        assert tag == 'graph'
        assert all(s.startswith('point ') for s in lines)
        raw.append([list(map(int, values)), sorted(list(map(int, s.split()[1:])) for s in lines)])
    assert raw[0] == raw[1]
    return raw[0]


def add_rows(result, info, labels, audit):
    hist, best, sig = audit
    z, g, m, groups, n, kept, fp, sq, hits, exact = info
    for key in ('all', str(g), f'{g}-{m}'):
        v = result.setdefault(key, [[0]*6, Counter(), [[], []]])
        for i, k in enumerate((1, n, kept, groups*kept, hits, exact)):
            v[0][i] += k
        v[1].update(dict(hist))
        for k, entry in enumerate(best):
            if entry:
                r = entry[:2]+[z, entry[2]]
                if not v[2][k] or r < v[2][k]:
                    v[2][k] = r


def totals(result):
    return {k: [v[0], sorted([a, b] for a, b in v[1].items()), v[2]]
            for k, v in sorted(result.items())}


def main():
    opts = ArgumentParser(description=__doc__)
    mode = opts.add_mutually_exclusive_group()
    mode.add_argument('--smoke', action='store_true')
    mode.add_argument('--full', action='store_true')
    mode.add_argument('--jobs', type=int, nargs='+', help='repeat the listed intervals')
    mode.add_argument('--pair', nargs=2, type=int, metavar=('INTERVAL', 'POSITION'))
    opts.add_argument('--workers', type=int, default=1)
    args = opts.parse_args()
    t, lists, jobs = verify()
    plan = t, lists
    if args.smoke:
        return smoke(plan)
    registry = json.loads((here/'summary.json').read_bytes())
    path = here/'matches.txt'
    assert digest(path.read_bytes()) == registry['sha256']
    data = path.read_bytes().splitlines()
    assert len(data) == len(jobs)
    if args.pair:
        z, i = args.pair
        assert 0 <= z < len(jobs)
        info, labels, audit = json.loads(data[z])
        assert 0 <= i < len(labels)
        p, q, correct = recover(plan, jobs[z], *labels[i])
        c = all_lags(p, q)
        assert c == direct(p, q)
        print('Correct short totals', correct, 'failed shifts', sum(v != -2 for v in c[1:]))
        print(json.dumps([signs(p), signs(q)]))
        print(json.dumps(c))
        return
    selected = list(range(len(data))) if not args.jobs else args.jobs
    assert len(set(selected)) == len(selected) and all(0 <= j < len(data) for j in selected)
    execute = args.full or args.jobs
    def task(z):
        if execute:
            obs, hits = compute(plan, jobs[z], z)
        info, labels, audit = json.loads(data[z])
        checked, points = check(plan, jobs[z], z, info, labels, z < 4 or z % 200 == 0)
        assert audit == checked
        if execute:
            assert info == obs and points == hits, z
        return info, labels, audit
    results = {}
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for k, v in enumerate(pool.map(task, selected), 1):
            add_rows(results, *v)
            if execute or k % 250 == 0:
                print('Checked', k, 'intervals through index', v[0][0], flush=True)
    summary = totals(results)
    if not args.jobs:
        assert summary == registry['table']
    for k, (counts, hist, best) in summary.items():
        print(k, counts, hist, best)


if __name__ == '__main__':
    main()
