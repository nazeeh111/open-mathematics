"""Check disjointness of the Hamming balls under the full normalized symmetry group."""
from collections import defaultdict
from itertools import product
from math import comb, gcd
import json

import graphs as G
from profiles import verify, column, here, digest
from runtime import run

if not __debug__:
    raise SystemExit("Enable assertions.")


def projections(templates):
    # Encode a letter v by (v+3)/2 ones in three bits. The XOR weight
    # of two such codes is half the absolute difference of the letters.
    def code(x):
        return sum(((1 << ((v+3)//2))-1) << (3*i) for i, v in enumerate(x))
    flat = [a for *_, u, v in templates for a in (u, v)]
    keys = [code(q) for q in flat]
    assert len(set(keys)) == len(keys) == 50
    mask = (1 << 333)-1
    count = 0
    extra = []
    # A zero minimum at shift zero must not hide a second small value.
    positive = [(sum(abs(a[r]-a[(r+c) % 111]) for r in range(111))//2, i, c)
                for i, a in enumerate(flat) for c in range(1, 111)]
    assert min(positive)[0] == 78
    assert [(i, c) for d, i, c in positive if d == 78] == [(19, 37), (19, 74), (23, 37), (23, 74)]
    for m in range(1, 111):
        if gcd(m, 111) != 1:
            continue
        for i, a in enumerate(flat):
            y = code(a[m*k % 111] for k in range(111))
            for shift in range(111):
                target = ((y >> (3*shift)) | (y << (333-3*shift))) & mask
                for j, x in enumerate(keys):
                    r = (x ^ target).bit_count()
                    if r > 32:
                        continue
                    count += 1
                    if i == j and m in (1, 10, 100):
                        assert shift == 0
                    if r == 0:
                        assert i == j and m in (1, 10, 100) and shift == 0
                    else:
                        assert r >= 30
                        if i == j and m in (11, 101, 110):
                            extra.append((i, m, shift, r))
    assert count == 213
    assert sorted(extra) == list(product((11, 13), (11, 101, 110), (0,), (30,)))
    raw = ''.join(' '.join(map(str, x))+'\n' for x in flat)
    assert run('check_affine', data=raw) == 'single 213 zero 150 ordered 180000 accepted 81 reversed 6\n'
    print('All affine comparisons at length 111 verified.', flush=True)


def positions(u):
    return [(t, h) for t in range(3) for h in range(12) if abs(column(u, t, h)) == 1]


def trits(a, n):
    v = [0]*n
    for j in range(n-1, -1, -1):
        a, v[j] = divmod(a, 3)
    assert not a
    return v


def text(t, data):
    yield '55 266655\n'
    for (g, k), group in sorted(data.items()):
        x, y = (positions(p) for p in t[k][4:])
        assert len(x)+len(y) == 55
        key = ''.join(str(r) for r, _ in x)+''.join(str(r+3) for r, _ in y)
        yield f'{g} {k} {key} {len(group)}\n'
        for a, b, z, i in group:
            v = trits(a, len(x))+trits(b, len(y))
            yield f'{z} {i} '+''.join(map(str, v))+'\n'


def reflected(g, k, templates, group):
    # In an exceptional comparison the first word can differ only
    # at the central column. Index its unchanged noncentral phases.
    x, y = templates[k][4:]
    c = positions(x)
    assert sum(abs(y[i]-y[-i % 111]) for i in range(111)) == 60
    index = defaultdict(list)
    for a, b, z, i in group:
        index[a].append(b)
    total = 0
    minimum = 667
    for a, vs in index.items():
        phases = trits(a, len(c))
        for p in range(3):
            translated = 0
            for h, (t, _) in zip(phases, c):
                translated = 3*translated+(h+p*t-p) % 3
            if translated not in index:
                continue
            q = 1+111*p
            u, _ = G.decode(g, x, a)
            v, _ = G.decode(g, x, translated)
            first = sum(((u >> i) ^ (v >> ((q*i-111*p) % 333))) & 1 for i in range(333))
            assert first == 2*int(p != 0)
            for b, d in product(vs, index[translated]):
                s, _ = G.decode(g, y, b)
                r, _ = G.decode(g, y, d)
                lifted = trits(d, len(positions(y)))
                depths = dict(zip(positions(y), lifted))
                for f in range(3):
                    dist = first+sum(((s >> i) ^ (r >> ((-q*i+111*f) % 333))) & 1
                                     for i in range(333))
                    alt = first+second(g, y, b, depths, p, f)
                    assert alt == dist
                    minimum = min(minimum, dist)
                    total += 1
    return total, minimum


def second(g, y, b, depths, p, f):
    # Repeat the distance using one column per orbit. At column 0,
    # the two moving triples contribute their literal signs.
    old = dict(zip(positions(y), trits(b, len(positions(y)))))
    def sign(t, h, l, phases, m):
        if h == 12:
            return (1-2*(l == 0)) if not t else y[37*t]//3
        v = column(y, t, h)
        if abs(v) == 3:
            return v//3
        return -v if l == (phases[t, h]+m*t*g) % 3 else v
    difference = 0
    for t in range(3):
        for h in range(13):
            # -2^h = 10^m 2^j, with j in [0,12).
            j = (h+6) % 12 if h < 12 else h
            m = 2 if h < 6 else 1
            if h < 12:
                assert (2**h+10**m*2**j) % 37 == 0
            for l in range(3):
                r = (-(1+3*p)*(t+3*l)+3*f) % 9
                if sign(t, h, l, old, 0) != sign(r % 3, j, r//3, depths, m):
                    difference += 1 if h == 12 else 3
    return difference


def main():
    t, lists, cells = verify()
    projections(t)
    raw = (here/'matches.txt').read_bytes()
    assert digest(raw) == json.loads((here/'summary.json').read_bytes())['sha256']
    data = defaultdict(list)
    for z, line in enumerate(raw.splitlines()):
        info, pairs, _ = json.loads(line)
        g, j, *_ = cells[z]
        k = lists[j][0]
        assert info[:2] == [z, g] and len(pairs) == info[8]
        for i, (a, b) in enumerate(pairs):
            data[g, k].append((a, b, z, i))
    assert len(data) == 50 and sum(map(len, data.values())) == 266655
    for group in data.values():
        assert len(group) == len({(a, b) for a, b, z, i in group})
    words = ''.join(text(t, data))
    assert run('packing', data=words) == 'all 266655 candidates 26629110 ident 1599930 near 0\n'
    assert run('check_packing', data=words) == 'normalized 11373780 comparisons 100764090\n'
    print('All comparisons of phase words verified.', flush=True)
    expected = iter([(20655, 54), (25155, 44), (21876, 54), (24528, 44)])
    for g, k in product((1, 2), (5, 6)):
        z = reflected(g, k, t, data[g, k])
        assert z == next(expected)
        print('Reversal', g, k, z, flush=True)
    # The count of labelled normalized pairs covered, without overlaps.
    n = 266655*333**2*216*4//3
    one = [comb(166, i)*comb(167, i) for i in range(9)]
    volume = sum(x*y for i, x in enumerate(one) for y in one[:9-i])
    print('Centers', n, 'ball', volume, 'total', n*volume)
    assert n == 8515902612960 and volume == 2359134168715484184669335439021


if __name__ == '__main__':
    main()
