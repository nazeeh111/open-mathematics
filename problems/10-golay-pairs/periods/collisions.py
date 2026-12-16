"""Replay the signed periods where original positions can coincide."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from subprocess import check_output, run
import os
import replay

N, M = 170, 85
HERE = Path(__file__).resolve().parent
RECORDS = HERE / 'records'
star = replay.gs.star


def possible(d, extra, k):
    # Test every directed difference including a doubled start, if present.
    rows = [0]*k
    for i, x in enumerate(d):
        for j, y in enumerate(d):
            if i != j:
                rows[(x-y) % k] ^= (2 << i) ^ (2 << j) ^ 1
        if extra >= 0:
            rows[(extra-x) % k] ^= 1
            rows[(x-extra) % k] ^= 1
    pivots = {}
    for row in rows[1:]:
        while row > 1:
            index = row.bit_length()
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
        if row == 1:
            return False
    return True


def candidates(k, p, t, d, extra):
    assert 151 <= k <= 166 and p in (3, 4, 5)
    assert len(set(t)) == 5 and len(set(d)) == len(d)
    assert all(0 <= x < k for x in t+d)
    assert (extra == -1 and len(d) == 17 or
            0 <= extra < k and extra not in d and len(d) == 15)
    assert possible(d, extra, k)
    b = N-k
    counts = Counter()
    projected = 0
    for x in d + ([extra, extra] if extra>=0 else []):
        for i, a in enumerate(t):
            r = (x+a) % k
            y = (N-1-r) % k
            counts[min(r,y)] += 1
            projected ^= 1 << (r if i<p else y)
    assert sum(counts.values()) == M
    assert all(counts[i] % 2 for i in range(b,M))
    assert sum(counts[i]//2 for i in range(b,M)) <= b//4
    assert all(counts[i] % 2 == (2*i==b-1) for i in range((b+1)//2))
    assert (projected >> b) ^ star(projected >> b,k-b) == (1 << (k-b))-1
    for i in range(b):
        assert ((projected >> i) ^ (projected >> (b-1-i))) & 1 == 0
    if b%2 and not (projected >> (b//2)) & 1:
        return
    fixed = projected & ((1<<M)-(1<<b))
    full = (1<<M)-1
    for choice in range(1 << ((b+1)//2)):
        s = fixed | choice
        for i in range(b//2):
            v = 1 ^ (((choice ^ projected) >> i) & 1)
            s |= v << (b-1-i)
        word = s | (star(full ^ s, M) << M)
        assert (word >> k) ^ (word & ((1<<k)-1)) == projected
        yield s if s&1 else full^s


def parse(data,lo,hi):
    rows = iter(data.decode('ascii').splitlines())
    masks = set()
    totals = Counter()
    for k in range(hi,lo-1,-1):
        for f in (3,4,7,5):
            successes = 0
            while True:
                row = next(rows).split()
                args = list(map(int, row[1:]))
                if row[0]=='end':
                    r, family, templates, starts, smaller, nodes, leaves, passed = args
                    assert (r, family) == (k,f) and successes == passed
                    assert 0 <= smaller <= leaves and starts == k*templates
                    totals.update(dict(templates=templates, starts=starts, smaller=smaller,
                                      nodes=nodes, leaves=leaves, passed=passed))
                    break
                assert row[0]=='hit' and args[:2]==[k,4 if f==7 else f]
                successes += 1
                masks.update(candidates(k,args[1],args[2:7],args[7:-1],args[-1]))
    assert next(rows,None) is None
    return sorted(masks),dict(totals)


def summarise(data,lo,hi):
    masks,totals = parse(data,lo,hi)
    records = [replay.terminal(s) for s in masks]
    reasons = Counter(v[-1] for v in records)
    if (lo, hi) == (151, 166):
        assert totals == dict(templates=121983, starts=19379358, smaller=946,
                              nodes=3000545075, leaves=52056, passed=17)
        assert len(masks) == 872 and reasons == {'nonunit':222, 'identity':650}
    print(lo,hi,totals,len(masks),dict(reasons))
    return ''.join('\t'.join(row)+'\n' for row in records)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--rerun', type=Path, help='Build and run in an empty directory')
    cli.add_argument('--emit', type=Path, help='Write the terminal table to a new file')
    args = cli.parse_args()
    reference = (RECORDS/'collisions.txt').read_bytes()
    if args.rerun:
        out = args.rerun.resolve()
        out.mkdir(parents=True,exist_ok=True)
        if any(out.iterdir()):
            raise ValueError('Supply an empty directory')
        run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra',
             HERE/'collisions.cpp','-o',out/'collisions'],check=True)
        actual = check_output([out/'collisions'])
        (out/'collisions.txt').write_bytes(actual)
        assert actual==reference
    text = summarise(reference,151,166)
    if args.emit:
        with args.emit.open('x') as f:
            f.write(text)
    assert (RECORDS/'lifts.tsv').read_text()==text


if __name__=='__main__':
    main()
