"""Check distance certificates for all graph matches or for selected intervals.

Each proof uses the 333 signs in each input word. The points to exclude
from its Hamming ball are arbitrary normalized sign pairs.
"""
from argparse import ArgumentParser
from base64 import b64decode
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from struct import unpack_from
from zlib import decompress
import json

from profiles import verify, digest, here
from runtime import run

if not __debug__:
    raise SystemExit('Enable assertions.')


@lru_cache(None)
def options(g, p):
    # Build all nine signs over a representative by its three natural
    # depths. Use the transport formula for the two other columns.
    start = 1
    for i in range(37, 333, 37):
        if p[i % 111] < 0:
            start |= 1 << i
    choices = []
    for t in range(3):
        for h in range(12):
            j = pow(2, h, 37)
            v = p[(37*t+75*j) % 111]
            bundle = []
            for depth in range(3):
                neg = 0
                for k in range(3):
                    for u in range(3):
                        r = t+3*((u+k*g*t) % 3)
                        y = j*pow(10, k, 37) % 37
                        i = (37*r+297*y) % 333
                        assert p[i % 111] == v
                        if (v < 0) ^ (abs(v) == 1 and u == depth):
                            neg |= 1 << i
                bundle.append(neg)
            if abs(v) == 1:
                choices.append(bundle)
            else:
                assert len(set(bundle)) == 1
                start |= bundle[0]
    return start, choices


def row(g, p, code):
    mask, choices = options(g, tuple(p))
    for seq in reversed(choices):
        code, x = divmod(code, 3)
        mask |= seq[x]
    assert code == 0 and mask.bit_count() == 166
    return f'{mask:0333b}'[::-1].replace('0', '+').replace('1', '-')


def unroll(raw, n):
    offset = 0
    for _ in range(n):
        b = raw[offset]
        offset += 1
        if b == 0:
            yield 0, [16, 0]
            continue
        assert 1 <= b <= 9
        m = b-1
        vals = [2*m]
        heads = int(m != 0)+sum(k+1 for k in range(m+1, 9))
        for _ in range(heads):
            kind = raw[offset]
            offset += 1
            assert kind in (0, 1, 2)
            vals.append(kind)
            if kind:
                vals.extend(unpack_from('<56h', raw, offset))
                offset += 112
        yield 1 if m == 8 else 2, vals
    assert offset == len(raw)


def inspect(plan, z, record, cert, regenerate):
    t, lists, jobs = plan
    stats, labels, audit = json.loads(record)
    index, counts, sig, compressed = json.loads(cert)
    assert index == z == stats[0] and stats[8] == len(labels)
    raw = decompress(b64decode(compressed, validate=True))
    assert digest(raw) == sig
    g, j, *_ = jobs[z]
    assert g == stats[1]
    v, w = t[lists[j][0]][4:]
    h = 10+111*g
    rows = []
    control = []
    predicted = []
    bins = [0]*4
    pairs = zip(labels, unroll(raw, len(labels)), strict=True)
    for i, ((a, b), (k, proof)) in enumerate(pairs):
        left, right = row(g, v, a), row(g, w, b)
        words = f'{z} {i} {h} {left} {right}'
        suffix = ' '.join(map(str, proof))
        bins[k] += 1
        rows.append(words+' '+suffix+'\n')
        if regenerate:
            control.append(words+'\n')
            predicted.append(f'{z} {i} {suffix}\n')
    assert bins == counts
    if regenerate:
        assert run('distance', data=''.join(control)) == ''.join(predicted)
    checked = run('verify_distance', data=''.join(rows)).splitlines()
    assert len(checked) == len(labels)
    visits = 0
    for i, line in enumerate(checked):
        k, j, nodes = map(int, line.split())
        assert k == z and i == j and nodes >= 0
        visits += nodes
    return bins, visits


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', nargs='+', type=int)
    parser.add_argument('--regenerate', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    plan = verify()
    file = (here/'matches.txt').read_bytes()
    assert digest(file) == json.loads((here/'summary.json').read_bytes())['sha256']
    records = file.splitlines()
    certs = (here/'distance.txt').read_bytes().splitlines()
    assert len(records) == len(certs) == len(plan[2]) == 3758
    jobs = args.jobs or list(range(3758))
    assert all(0 <= z < 3758 for z in jobs) and len(set(jobs)) == len(jobs)
    def work(z):
        return inspect(plan, z, records[z], certs[z], args.regenerate)
    total = [0]*4
    visited = 0
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for i, (v, count) in enumerate(pool.map(work, jobs), 1):
            total = [x+y for x, y in zip(v, total)]
            visited += count
            if i % 100 == 0:
                print('Intervals', i, total, 'nodes', visited, flush=True)
    if not args.jobs:
        assert sum(total) == 266655
    print('Distance at least 18', len(jobs), total, 'nodes', visited)


if __name__ == '__main__':
    main()
