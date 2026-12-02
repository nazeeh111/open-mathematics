"""Independent small coverage checks; no solver run, safe during live enumeration."""
from pathlib import Path
from itertools import product, combinations
from collections import Counter
import argparse
import gzip
import hashlib
import json

HERE = Path(__file__).resolve().parent
N = 136
J = (1 << N) - 1
ATOMS = (3, 0x139, 0x1d7)
CENTRAL = {0x33333333333333333, 0x55555555555555555}


def multiply(a, b):
    out = 0
    while a:
        if a & 1:
            out ^= b
        a >>= 1
        b <<= 1
    return out


def divide(a, b):
    out = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        out ^= 1 << shift
        a ^= b << shift
    assert a == 0
    return out


def polynomial(exponents):
    out = 1
    for atom, count in zip(ATOMS, exponents):
        for _ in range(count):
            out = multiply(out, atom)
    return out


def primitive_count(exponents):
    # Inclusion-exclusion among a divisible by each distinct atom of P.
    total = 0
    active = [i for i, count in enumerate(exponents) if count]
    for bits in product((0, 1), repeat=len(active)):
        exps = list(exponents)
        for i, bit in zip(active, bits):
            exps[i] -= bit
        p = polynomial(exps)
        if p.bit_count() % 2 == 0:
            total += (-1) ** sum(bits) * (1 << ((p.bit_length() - 1) // 2))
    return total


def expected_factors():
    result = {}
    exps = {}
    assert polynomial((7, 8, 8)) == J
    for v, a, b in product((1, 2, 4), range(9), range(9)):
        d = v + 8 * (a + b)
        if 57 <= d <= 67:
            p = polynomial((v, a, b))
            if p not in CENTRAL:
                result[p] = divide(J, p)
                exps[p] = (v, a, b)
    assert len(result) == 40
    assert Counter(p.bit_length()-1 for p in result) == {d: 8 for d in (57, 58, 60, 65, 66)}
    assert sum(1 << ((p.bit_length()-1)//2) for p in result) == 118111600640
    assert sum(primitive_count(exps[p]) for p in result) == 69080186880
    return result, exps


def central_coverage():
    classes = [(e, a, b) for e, a, b in product((3, 5, 6), range(9), range(9))
               if e + 8*(a+b) <= 134]
    checked = 0
    for left, right in product(classes, repeat=2):
        if any(a+b < minimum for a, b, minimum in zip(left, right, (8, 8, 8))):
            continue
        dl = left[0] + 8*sum(left[1:])
        dr = right[0] + 8*sum(right[1:])
        # At least one orientation has a short P of degree at most67.
        assert max(dl, dr) >= 68
        for own, other, dg, dh in ((left, right, dl, dr), (right, left, dr, dl)):
            p_degree = 135-dg
            if p_degree not in (65, 66) or own[1:] != (4, 4):
                continue
            if other[1:] == (4, 4):
                # Exactly the separately proved central theorem's hypotheses.
                assert own[1:] == other[1:] == (4, 4)
            else:
                assert min(other[1:]) >= 4 and max(other[1:]) >= 5
                assert dh >= 75 and 135-dh <= 60 and dh > dg
            checked += 1
    return checked


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(work, complete):
    factors, exponents = expected_factors()
    central_pairs = central_coverage()
    metadata = json.loads((work/'manifest.json').read_text())
    assert {int(p, 16): int(q, 16) for p, q in metadata['factors'].items()} == factors
    assert set(map(lambda x: int(x, 16), metadata['central_omissions'])) == CENTRAL
    assert digest(work/'solver') == metadata['binary_sha256']
    for filename, expected in metadata['sources'].items():
        path = HERE / filename
        if not path.exists():
            path = HERE.parent / filename
        assert digest(path) == expected, filename
    width = metadata['width']
    planned = {(p, low, low+width) for p in factors
               for low in range(0, 1 << ((p.bit_length()-1)//2), width)}
    assert len(planned) == 3520
    from run_fixed import plan
    actual_plan = list(plan())
    assert len(actual_plan) == len(set(actual_plan)) == 3520
    assert set(actual_plan) == planned
    found = set()
    ordered_pairs = set()
    counts = {p: Counter() for p in factors}
    for receipt in work.glob('*.json'):
        if receipt.name in ('manifest.json', 'complete.json') or receipt.name.startswith(('audit-', 'review-')):
            continue
        obj = json.loads(receipt.read_text())
        if 'job' not in obj:
            continue
        job = tuple(obj['job'])
        assert job in planned and job not in found
        p, lo, hi = job
        log = receipt.with_suffix('.gz')
        assert digest(log) == obj['sha256']
        with gzip.open(log, 'rt') as src:
            lines = src.read().splitlines()
        summary = lines[-1].split()
        assert summary[:2] == ['summary', str(p.bit_length()-1)]
        assert int(summary[2], 16) == p and list(map(int, summary[3:5])) == [lo, hi]
        keys = ('enumerated', 'nonprimitive', 'first_descent', 'no_partition',
                'feasible', 'partitions', 'second_descent', 'pending')
        c = dict(zip(keys, map(int, summary[5:-1]), strict=True))
        assert c == obj['counts']
        assert c['enumerated'] == hi-lo == sum(c[k] for k in keys[1:5])
        assert c['partitions'] == c['second_descent'] + c['pending']
        assert len(lines)-1 == c['pending'] and all(x.startswith('pair ') for x in lines[:-1])
        for line in lines[:-1]:
            tag, factor, seed, ss, tt = line.split()
            seed, s, t = int(seed), int(ss, 16), int(tt, 16)
            assert tag == 'pair' and int(factor, 16) == p and lo <= seed < hi
            assert (s, t) not in ordered_pairs
            ordered_pairs.add((s, t))
            d = p.bit_length()-1
            a = 1 | ((p >> (d//2+1) << (d//2+1)) ^ (1 << d))
            gray = seed ^ (seed >> 1)
            for bit in range(d//2):
                if (gray >> bit) & 1:
                    a ^= (1 << (bit+1)) | (1 << (d-bit-1))
            assert multiply(a, factors[p]) == s
            for mask in (s, t):
                assert mask & 1 and mask.bit_length() <= 136
                assert mask ^ int(f'{mask:0136b}'[::-1], 2) == J
            assert multiply(s, t) == multiply(J, s & t)
        counts[p].update(c)
        found.add(job)
    if complete:
        assert found == planned
        for p, c in counts.items():
            assert c['enumerated'] == 1 << ((p.bit_length()-1)//2)
            assert c['enumerated']-c['nonprimitive'] == primitive_count(exponents[p])
    return dict(central_exponent_pairs_checked=central_pairs, planned_shards=len(planned),
                checked_receipts=len(found), complete=found == planned,
                checked_raw=sum(c['enumerated'] for c in counts.values()),
                pending=sum(c['pending'] for c in counts.values()))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work', type=Path, default=HERE/'.run/full-fixed136')
    cli.add_argument('--complete', action='store_true')
    args = cli.parse_args()
    print(json.dumps(audit(args.work, args.complete), sort_keys=True))
