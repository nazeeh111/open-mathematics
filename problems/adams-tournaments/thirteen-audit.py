"""Exhaust the marked exceptions, count labelled bases and audit shard coverage."""
from collections import Counter
from itertools import combinations, groupby, permutations, product
from math import comb
from pathlib import Path
import sys


def labelled():
    # The old vertices of a fixed score form a class. Choose how many
    # are beaten by the new last label, with the indicated multiplicity.
    hist = Counter({(): 1})
    for n in range(1, 12):
        updated = Counter()
        for scores, freq in hist.items():
            blocks = [(v, len(list(g))) for v, g in groupby(scores)]
            for profile in product(*(range(m+1) for _, m in blocks)):
                ways = freq
                new = [sum(profile)]
                for a, (v, m) in zip(profile, blocks):
                    ways *= comb(m, a)
                    new.extend([v]*a + [v+1]*(m-a))
                updated[tuple(sorted(new))] += ways
        hist = updated
        assert sum(hist.values()) == 1 << (n*(n-1)//2)
    return sum(value for scores, value in hist.items() if scores[0] >= 2 and scores[-1] <= 8)


def check_shards(path, failures):
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    assert all(len(r) == 10 and min(r) >= 0 for r in rows)
    assert [r[0] for r in rows] == list(range(256))
    assert all(r[1] == len(range(r[0], 191536, 256)) for r in rows)
    _, nine, ten, eleven, p4, p5, detailed, bad, sample, mass = map(sum, zip(*rows))
    assert nine == 191536 and bad == len(failures)
    exact = labelled()
    assert mass == 2520*27720*exact
    print('parent types', nine, 'ten and eleven encodings', ten, eleven)
    print('eligible tests by degree', p4, p5, 'detailed choices', detailed)
    print('matrix checksum', sample, 'labelled bases', exact)
    print('nonnegative groups', bad)


def total(g):
    # Fix the least letter, grow the visited set in increasing mask order.
    # Labels are distinct, and no walk through two labels can close.
    n = len(g)
    answer = 0
    for root in range(n-2):
        table = [{} for _ in range(1 << (n-root-1))]
        table[0][root] = 1
        for used, ends in enumerate(table):
            for v, value in ends.items():
                if g[v] >> root & 1:
                    assert used.bit_count() >= 2
                    answer += value
                free = (g[v] >> (root+1)) & ~used
                while free:
                    bit = free & -free
                    target = table[used | bit]
                    dest = root + bit.bit_length()
                    target[dest] = target.get(dest, 0) + value
                    free ^= bit
    return answer


def flip(g, i, j):
    assert g[i] >> j & 1
    h = list(g)
    h[i] ^= 1 << j
    h[j] ^= 1 << i
    return tuple(h)


def path_table(h):
    # Simple paths counted in order of used sets, independently of the
    # two insertion tables. Diagonal ones stand for singleton words.
    size = len(h)
    ans = []
    for start in range(size):
        vector = [0]*size
        dp = {(1 << start, start): 1}
        while dp:
            nxt = Counter()
            for (mask, v), count in dp.items():
                vector[v] += count
                free = h[v] & ~mask
                while free:
                    b = free & -free
                    nxt[mask|b, b.bit_length()-1] += count
                    free ^= b
            dp = nxt
        ans.append(vector)
    return ans


def parse(line):
    prefix, rows = line.split(' rows ')
    before, diff = prefix.split(' delta ')
    assert before in ('nonnegative mark d 4', 'nonnegative mark d 5')
    g = tuple(map(int, rows.split()))
    assert len(g) == 13 and g[12] >> 11 == 1
    assert all(0 <= v < 8192 and not v >> i & 1 for i, v in enumerate(g))
    assert all((g[i] >> j ^ g[j] >> i) & 1 for i, j in combinations(range(13), 2))
    d = int(before[-1])
    assert g[12].bit_count() == d and (g[12] & g[11]).bit_count() >= 2
    assert all(d <= v.bit_count() <= 12-d for v in g)
    assert int(diff) >= 0
    return g, d, int(diff)


def expand(line):
    g, d, peak = parse(line)
    H = tuple(row & 2047 for row in g[:11])
    X = g[12] & 2047
    common = (X & g[11]).bit_count()
    P = path_table(H)
    candidates = {}
    for Y in range(2048):
        if (X & Y).bit_count() != common:
            continue
        r = tuple(v | ((1-(Y >> i & 1)) << 11) | ((1-(X >> i & 1)) << 12)
                  for i, v in enumerate(H)) + (Y, g[12])
        if not all(d <= a.bit_count() <= 12-d for a in r):
            continue
        def count(A, B):
            return sum(P[i][j] for i in range(11) if A >> i & 1
                       for j in range(11) if not B >> j & 1)
        candidates[r] = count(X, Y)-count(Y, X)
    assert candidates[g] == peak == max(candidates.values())
    return [(t, v) for t, v in candidates.items() if v >= 0], len(candidates)


def modules(g):
    """Enumerate all nontrivial proper modules by the external test."""
    return [tuple(v for v in range(13) if mask >> v & 1)
            for mask in range(1,8191) if mask.bit_count() >= 2
            and all(not (g[i] & mask) or (g[i] & mask) == mask
                    for i in range(13) if not mask >> i & 1)]


def canonical(g, marked):
    # Invariant partition followed by exact permutations within cells.
    # Give tail and head individual colors when the arc is distinguished.
    cells = [(12,), (11,), tuple(range(11))] if marked else [tuple(range(13))]
    while True:
        masks = [sum(1 << i for i in cell) for cell in cells]
        fine = []
        for cell in cells:
            groups = {}
            for i in cell:
                vector = tuple((g[i] & m).bit_count() for m in masks)
                groups.setdefault(vector, []).append(i)
            fine.extend(tuple(groups[v]) for v in sorted(groups))
        if len(fine) == len(cells):
            break
        cells = fine

    def key(blocks):
        seq = sum(blocks, ())
        return tuple(sum(((g[i] >> j) & 1) << t for t,j in enumerate(seq)) for i in seq)

    return min(map(key,product(*(permutations(cell) for cell in cells))))


def verify(failures):
    seen = {}
    count = raw = 0
    for line in failures:
        exceptions, valid = expand(line)
        count += valid
        raw += len(exceptions)
        for g, value in exceptions:
            assert seen.setdefault(g, value) == value
    print('feasible Y in reported groups', count, 'nonnegative with repetitions', raw)
    print('distinct labelled exceptions', len(seen))
    triangle = prime = 0
    oriented, pointed = {}, {}
    profiles = Counter()
    for index, (g, value) in enumerate(sorted(seen.items())):
        base = total(g)
        after = {i: total(flip(g, 12, i)) for i in range(12) if g[12] >> i & 1}
        assert after[11]-base == value
        assert min(after.values()) < base
        labels = modules(g)
        pr = not labels
        cyc = any(len(L)==3 and all(sum(g[i] >> j & 1 for j in L)==1 for i in L)
                  for L in labels)
        triangle += cyc
        prime += pr
        full = oriented.setdefault(canonical(g, False), len(oriented))
        pointed_id = pointed.setdefault(canonical(g, True), len(pointed))
        common = {i:(g[12] & g[i]).bit_count() for i in after}
        score = {i:g[i].bit_count() for i in after if common[i] >= 2}
        best = [i for i in score if score[i] == max(score.values())]
        profiles[g[12].bit_count(),g[11].bit_count(),common[11],max(score.values())] += 1
        assert 11 not in best and all(after[i]<base for i in best)
        print(index, 'rows', *g)
        print('original', base, 'after', *(f'12>{i}={a}' for i, a in after.items()),
              'marked change', value, 'selection', *best)
        print('type', full, 'marked type', pointed_id, 'prime', int(pr),
              'modules', *labels, flush=True)
    print('types', len(oriented), 'marked types', len(pointed))
    print('with a triangle module', triangle, 'prime', prime)
    for key in sorted(profiles):
        print('tail head common best', *key, 'count', profiles[key])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    if len(sys.argv) != 3:
        raise SystemExit('usage: python3 thirteen-audit.py thirteen.txt thirteen-exceptions.txt')
    exceptions = Path(sys.argv[2]).read_text().splitlines()
    check_shards(Path(sys.argv[1]), exceptions)
    verify(exceptions)
