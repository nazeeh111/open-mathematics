#!/usr/bin/env python3
"""Check a complete independent run against the signed-period certificate.

Usage: python3 compare.py independent.txt covers.txt masks.tsv
No routines are imported from the original search or its replay.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

N = 170
M = N // 2
J = (1 << N) - 1
TOP = 1 << (N - 1)
FAMILIES = (3, 4, 7, 5)
GROUPS = {(k, family) for k in range(167, 339) for family in FAMILIES}
COVERS_HASH = 'c38e3a6ffb891c1e8c8a22c54c406718d50506c2502150e5d22b02131e991c7a'
MASKS_HASH = '21831b764915bf470db47dcb141f174c9649bb0701a6f247e4ca463c2d302762'


def require(ok, details):
    if not ok:
        raise ValueError(details)


def read_text(path, expected_hash=None):
    raw = Path(path).read_bytes()
    digest = sha256(raw).hexdigest()
    print(Path(path).name, digest)
    if expected_hash:
        require(digest == expected_hash, 'wrong reference file')
    return raw.decode('ascii').splitlines()


def expand(first):
    require(len(first) == M and set(first) <= set('01') and first[0] == '1', first)
    return sum(1 << (i if b == '1' else N-1-i) for i, b in enumerate(first))


def parse(lines):
    groups, visits, hits = {}, {}, Counter()
    batch = []
    for line in lines:
        fields = line.split()
        tag, k, label = fields[0], int(fields[1]), int(fields[2])
        if tag == 'hit':
            require(len(fields) == 26, line)
            tile = tuple(map(int, fields[3:8]))
            starts = tuple(sorted(map(int, fields[8:25])))
            require(len(set(tile)) == 5 and len(set(starts)) == 17, line)
            require(min(tile+starts) >= 0 and max(tile+starts) < k, line)
            batch.append((k, label, tile, starts, expand(fields[25])))
            continue
        require(tag == 'end' and len(fields) == 9, line)
        key = k, label
        require(key not in groups, key)
        a, b, c, visited, d, e = map(int, fields[3:])
        groups[key] = a, b, c, d, e
        visits[key] = visited
        require(len(batch) == e, key)
        for record in batch:
            require(record[:2] == (k, 4 if label == 7 else label), key)
            hits[key, record] += 1
        batch.clear()
    require(not batch and groups.keys() == GROUPS, 'incomplete group list')
    return groups, visits, hits


def rotate(poly):
    # Multiplication by z modulo z^170+1.
    return ((poly << 1) & J) | (poly >> (N-1))


def partner(s):
    # The constant term of S' is prescribed to be 1. Solve the remaining
    # 169-variable linear system modulo J by a basis of products z^j S.
    # A dependence means multiplication by S is singular because the
    # powers z^1,...,z^169 are a basis modulo J.
    vectors = {}
    term = s
    for j in range(1, N):
        term = rotate(term)
        v = term ^ (J if term & TOP else 0)
        u = 1 << j
        while v:
            p = v.bit_length()-1
            if p not in vectors:
                vectors[p] = (v, u)
                break
            v ^= vectors[p][0]
            u ^= vectors[p][1]
        else:
            require(u and not (u & 1), 'invalid dependence')
            return None
    target = TOP ^ s
    if target & TOP:
        target ^= J
    answer = 1
    while target:
        pivot = target.bit_length()-1
        v, u = vectors[pivot]
        target ^= v
        answer ^= u
    require(answer & 1 and answer <= J, 'invalid normalized partner')
    return answer


def product(a, b):
    # Ordinary multiplication over F2, without folding.
    result = 0
    for j in range(N):
        if (b >> j) & 1:
            result ^= a << j
    return result


def reject(s):
    q = partner(s)
    if q is None:
        return None, 'nonunit'
    mismatch = product(s, q) ^ TOP
    # Confirm the congruence before checking the stronger identity.
    residue = mismatch
    while residue.bit_length() >= N:
        residue ^= J << (residue.bit_length() - N)
    require(residue == 0, ('invalid congruence', hex(s), hex(q)))
    difference = mismatch ^ product(J, s & q)
    require(difference != 0, ('surviving identity', hex(s), hex(q)))
    return q, 'identity'


def compare(independent, reference_covers, reference_masks):
    observed, nodes, records = parse(read_text(independent))
    expected, old_nodes, old_records = parse(read_text(reference_covers, COVERS_HASH))
    for key in sorted(GROUPS):
        require(observed[key] == expected[key], (key, observed[key], expected[key]))
    require(records == old_records, (records-old_records, old_records-records))
    print('Matched groups', len(observed), 'and passing records', sum(records.values()))
    print('Search visits', sum(nodes.values()), 'compared with', sum(old_nodes.values()),
          'in reference, differing in', sum(nodes[k] != old_nodes[k] for k in GROUPS), 'groups')
    print('family   templates     starts   viable   covers   pass')
    for family in FAMILIES:
        rows = [row for (_, f),row in observed.items() if f == family]
        t, s, v, c, p = (sum(items) for items in zip(*rows))
        print(f'{family:6} {t:11} {s:10} {v:8} {c:8} {p:6}')
    checks = {s:reject(s) for s in sorted({rec[-1] for key,rec in records})}
    reference = {}
    for line in read_text(reference_masks, MASKS_HASH):
        a, b, reason = line.split()
        s = int(a,16)
        require(s not in reference, 'duplicate reference mask')
        reference[s] = (None if b == '-' else int(b,16), reason)
    require(checks == reference, 'mask, partner, or rejection mismatch')
    print('Matched normalized masks', len(checks), 'and every partner and rejection')
    print('Rejections', dict(sorted(Counter(reason for q,reason in checks.values()).items())))


if __name__ == '__main__':
    compare(*sys.argv[1:])
