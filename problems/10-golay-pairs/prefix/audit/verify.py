#!/usr/bin/env python3
"""Independent verifier for reciprocal-filter records. Python 3.10+, standard library.

python3 -B audit/verify.py records/prefixes.txt --languages records/words.jsonl
python3 -B audit/verify.py records/prefixes.txt --complete --compare records/pade.txt

Each --compare file comes from alternate.cpp. Its direct mode includes
both leading signs. Its pade mode uses the manuscript's prefix normalization.
The verifier expects the complete prescribed degree/prime grid through the
requested cutoff in the positional files. A partial comparison covers only
the groups it reports. The table through degree sixteen is checked explicitly.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import product
from math import gcd, factorial
from pathlib import Path
from time import process_time
import json

from matrix_check import require, gram, dets, lags, prime_checks


def prime_root(p):
    return next(r for r in range(1, p) if (r*r+1) % p == 0)


def read_inputs(paths, through):
    groups, raw = {}, defaultdict(dict)
    for path in paths:
        unfinished = set()
        for line in path.read_text().splitlines():
            name, ds, ps, *rest = line.split()
            d, p = int(ds), int(ps)
            key = (d, p)
            require(key not in groups, 'duplicate or misplaced group', key)
            if name == 'word':
                n, *w = map(int, rest)
                require(len(w) == d+1 and w[0] == 1 and w[-1] == prime_root(p)
                        and all(0 <= s < p for s in w) and n > d, 'record', line)
                require(tuple(w) not in raw[key], 'duplicate filter', line)
                raw[key][tuple(w)] = n
                unfinished.add(key)
            else:
                require(name == 'group', 'record type', line)
                root, steps, unique, extensions, walked, terminal, count = map(int, rest)
                require(root == prime_root(p) and count == len(raw[key]), 'counts', key)
                limit = 4**(d-1)//(2 if d%2 == 0 else 1)
                require(1 <= steps and limit >= unique >= extensions >= terminal >= count
                        and walked >= extensions, 'counter order', key)
                groups[key] = (unique, extensions, count)
                unfinished.discard(key)
        require(not unfinished, 'missing group', unfinished)
    primes = (5, 13, 17, 29, 37, 41, 53, 61)
    required = {(d, p) for d in range(2, through+1)
                for p in primes[:5+(d>10)+(d>12)+(d>14)]}
    require(set(groups) == required, 'degree-prime grid mismatch', required ^ set(groups))
    print('input groups', len(groups), 'normalized records', sum(map(len, raw.values())))
    return groups, raw


def expand(raw):
    all_filters = defaultdict(dict)
    for (d, p), words in raw.items():
        for w, n in words.items():
            orbit = {w}
            todo = [w]
            while todo:
                a = todo.pop()
                flipped = tuple((s if i%2 == 0 else -s) % p for i, s in enumerate(a))
                reverse = tuple(v*pow(a[-1], -1, p) % p for v in a[::-1])
                for v in (flipped, reverse):
                    if v not in orbit:
                        orbit.add(v)
                        todo.append(v)
            for t in orbit:
                prior = all_filters[d, p].setdefault(t, n)
                require(prior == n, 'shortest length conflict', t)
    return all_filters


def compare(paths, groups, raw, full, require_complete=False):
    seen = defaultdict(set)
    for path in paths:
        filters = {}
        pending = None
        for line in path.read_text().splitlines():
            kind, ds, ps, *rest = line.split()
            key = (int(ds), int(ps))
            require(key in groups and pending in (None, key), 'comparison group', key)
            if kind == 'filter':
                length, *w = map(int, rest)
                require(tuple(w) not in filters, 'duplicate comparison', line)
                filters[tuple(w)] = length
                pending = key
                continue
            counts = tuple(map(int, rest))
            require(key not in seen[kind] and len(counts) == 3, 'repeated comparison', key)
            if kind == 'direct':
                require(counts[0] == 2*key[1]**(key[0]-1), 'coefficient count', key)
                expected = full[key]
            else:
                require(kind == 'pade' and groups[key] == counts, 'pade counts',
                        key, groups[key], counts)
                expected = raw[key]
            require(counts[-1] == len(filters) and filters == expected,
                    'filter list mismatch', key, filters, expected)
            filters = {}
            pending = None
            seen[kind].add(key)
        require(not filters, 'incomplete comparison', path)
    if require_complete:
        require(seen['pade']==set(groups), 'incomplete independent traversal')
    for kind, checks in sorted(seen.items()):
        print(kind, len(checks), 'matching groups', sorted(checks))
        if kind == 'pade':
            print('matching nonsingular and extendible counts',
                  sum(groups[g][0] for g in checks), sum(groups[g][1] for g in checks))


def rank(a, p):
    b = [[x % p for x in row] for row in a]
    r = 0
    for j in range(len(b[0])):
        i = next((h for h in range(r, len(b)) if b[h][j]), None)
        if i is None:
            continue
        b[r], b[i] = b[i], b[r]
        inv = pow(b[r][j], -1, p)
        for i in range(r+1, len(b)):
            c = b[i][j] * inv % p
            if c:
                b[i][j:] = [(x-c*y) % p for x, y in zip(b[i][j:], b[r][j:])]
        r += 1
    return r


def primitive(w, p):
    d = len(w)-1
    # Sylvester matrix of W and W#, d shifts of each row.
    rows = [[0]*j + list(v) + [0]*(d-j-1) for v in (w, w[::-1]) for j in range(d)]
    return rank(rows, p) == 2*d


def quotient_graph(w, p):
    """Use the last d coefficients of C=A/W, not letter residuals.

    An accepted finite word at a primitive filter must have A=W*C and
    B=W#*C/root, so termination means the last d entries of C vanish.
    """
    d = len(w)-1
    inv = pow(prime_root(p), -1, p)
    zero = (0,)*d
    ids = {zero: 0}
    queue = deque([zero])
    adj, parents = defaultdict(list), defaultdict(list)
    while queue:
        h = queue.popleft()
        start = ids[h]
        shift_a = sum(map(int.__mul__, w[1:], h))
        shift_b = sum(map(int.__mul__, w[-2::-1], h))
        for a in (-1, 1):
            c = (a-shift_a) % p
            b = (w[-1]*c+shift_b)*inv % p
            if b not in (1, p-1):
                continue
            child = (c,) + h[:-1]
            if child not in ids:
                ids[child] = len(ids)
                queue.append(child)
            stop = ids[child]
            adj[start].append(((a, 1 if b == 1 else -1), stop))
            parents[stop].append(start)
    # Backward reachability and deletion of sinks in the interior graph.
    active = {0}
    queue.append(0)
    while queue:
        for parent in parents[queue.popleft()]:
            if parent not in active:
                active.add(parent)
                queue.append(parent)
    degree = {i: sum(j in active and j != 0 for col, j in adj[i]) for i in active if i}
    queue.extend(i for i, degree_i in degree.items() if not degree_i)
    tails = {0: [()]}
    while queue:
        i = queue.popleft()
        tails[i] = [(letter,) + suffix for letter, j in adj[i] if j in active
                    for suffix in tails[j]]
        require(1 <= len(tails[i]) <= 4, 'unusual suffix count', w, i)
        for parent in parents[i]:
            if parent:
                degree[parent] -= 1
                if not degree[parent]:
                    queue.append(parent)
    require(len(tails) == len(active), 'cycle on return path', p, w)
    words = [(letter,) + suffix for letter, j in adj[0] if j in active for suffix in tails[j]]
    return len(ids), len(active), sorted(words)


def columns_to_rows(cols):
    return tuple(zip(*cols))


def conv(x, y):
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    return z


def check_filter(pair, w, p):
    a, b = pair
    lam = prime_root(p)
    x, y = conv(a, w[::-1]), conv(b, w)
    require(len(x) == len(y) and all((u-lam*v) % p == 0 for u, v in zip(x, y)),
            'tail convolution', w, pair)


def inner(a, b):
    x, y = (conv(r[::-1], s) for r, s in zip(a, b))
    return [u+v for u, v in zip(x, y)]


def check_rank(pair, p, d):
    m = len(pair[0]) + 2
    g = gram(pair[0]*2, pair[1]*2, m)
    require(rank(g, p) == d and rank([row[:d] for row in g[:d]], p) == d,
            'rank on repeated word', d, p)
    for i, value in enumerate(dets(g)):
        require(value <= factorial(i) and value % (p**max(0, i-d)) == 0,
                'factorial divisibility', d, p, i)


def check_dilation(a, b, w, p, h, q, constant):
    n = h*q
    length = len(a[0])
    stretched = [0]*(h*(len(w)-1)+1)
    stretched[::h] = w
    successes = 0
    for signs in product((-1, 1), repeat=2*n):
        e, f = signs[:n], signs[n:]
        rows = [[0]*(n*length) for _ in range(2)]
        for r, (x, y) in enumerate(zip(e, f)):
            block = a if x == y else b
            start = r % h + (r//h)*length*h
            for j, row in enumerate(block):
                for k, v in enumerate(row):
                    rows[j][start+h*k] = x*v
        check_filter(rows, stretched, p)
        if not any(lags(*rows)):
            require(constant and not any(lags(e, f)), 'compression', e, f)
            successes += 1
    require(bool(successes) == constant, 'dilation controls')
    print('dilation h,q', h, q, 'accepted pairs', 4**n, 'Golay', successes)


def check_languages(path, raw, full, through):
    data = {}
    for line in path.read_text().splitlines():
        record = json.loads(line)
        key = (record[0], tuple(record[1]))
        require(key not in data, 'duplicate language', key)
        data[key] = record
    table = defaultdict(Counter)
    checked = set()
    graph_counts = Counter()
    demo = (1, 4, 4, 2, 2, 4, 4, 4, 3, 3, 2)
    used = 0
    for (d, p), filters in sorted(full.items()):
        for w, n in sorted(filters.items()):
            require(primitive(w, p), 'resultant zero', w)
            h = gcd(*(i for i, x in enumerate(w) if x))
            if h > 1:
                require(n == h*full[d//h, p].get(w[::h], -1), 'dilation', w)
                table[d]['dilation'] += 1
                continue
            reachable, live, words = quotient_graph(w, p)
            require(len(words) == 4 and len(set(words)) == 4
                    and all(len(v) == n for v in words), 'return count/length', w)
            require(all(tuple((-x, -y) for x, y in v) in words for v in words),
                    'sign reversal', w)
            if w in raw[d, p]:
                require(any(v[0] == (1, 1) and (d%2 or v[1][0] == 1) for v in words),
                        'prefix normalization', w)
            rows = list(map(columns_to_rows, words))
            for pair in rows:
                check_filter(pair, w, p)
            a, b = rows[:2]
            # Equivalent to the stated identities for u=(a+b)/2, v=(a-b)/2.
            twice = inner(a, a)
            require(twice == inner(b, b) and not any(inner(a, b)), 'orthogonality', w)
            require(twice[n-1] == 2*n and all(s % 2 == 0 for s in twice), 'norm', w)
            f = [[i-n+1, s//2] for i, s in enumerate(twice) if s]
            encode = lambda pair: [''.join('+' if x == 1 else '-' for x in row) for row in pair]
            wanted = [p, list(w), n, f, reachable, live, encode(a), encode(b)]
            require(data.pop((p, w)) == wanted, 'language mismatch', p, w)
            used += 1
            graph_counts['reachable'] += reachable
            graph_counts['live'] += live
            graph_counts['returns'] += len(words)
            constant = len(f) == 1
            table[d][n if constant else 'nonconstant'] += 1
            require(p == (13 if constant and n == 26 else 5), 'field', d, p, w)
            if constant:
                require(n in (10, 20, 26, 40), 'new block length', n)
            if (d, p) not in checked:
                check_rank(a, p, d)
                checked.add((d, p))
                if d == 4:
                    check_dilation(a, b, w, p, 2, 2, True)
            if w == demo and p == 5:
                require(f == [[-7, 10], [0, 30], [7, 10]], 'example norm')
                check_dilation(a, b, w, p, 3, 1, False)
    require(not data, 'unmatched languages', list(data)[:5])
    expected = [(0, 8, 0, 0, 0), (0, 8, 0, 0, 0), (0, 0, 0, 0, 4),
                (0, 0, 4, 0, 0), (8, 0, 0, 4, 0), (0, 0, 16, 0, 0),
                (8, 0, 0, 0, 4), (0, 0, 16, 0, 8), (12, 0, 4, 0, 28),
                (0, 0, 0, 0, 64), (4, 0, 16, 0, 68)]
    expected = [row[:4]+(0,row[-1]) for row in expected]
    expected += [(8, 0, 16, 0, 8, 32), (12, 0, 0, 0, 0, 48)]
    require(not table[2] and not table[3], 'low-degree filter')
    for d in range(4, through+1):
        counts = table[d]
        print('degree', d, dict(counts))
        row = tuple(counts[k] for k in ('dilation', 10, 20, 26, 40, 'nonconstant'))
        require(row == expected[d-4] and sum(row) == sum(counts.values()),
                'printed table', d, row)
    print('spacing one', used, 'proper dilations', sum(x['dilation'] for x in table.values()))
    print('graphs', dict(graph_counts), 'rank examples', len(checked))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('records', nargs='+', type=Path)
    parser.add_argument('--languages', type=Path)
    parser.add_argument('--through', type=int, choices=range(2, 17), default=16)
    parser.add_argument('--complete',action='store_true',help='require matching Padé data in every group')
    parser.add_argument('--compare', nargs='+', default=[], type=Path)
    args = parser.parse_args()
    prime_checks()
    groups, raw = read_inputs(args.records, args.through)
    full = expand(raw)
    compare(args.compare, groups, raw, full, args.complete)
    if args.languages:
        check_languages(args.languages, raw, full, args.through)
    print('CPU seconds', round(process_time(), 4))


if __name__ == '__main__':
    main()
