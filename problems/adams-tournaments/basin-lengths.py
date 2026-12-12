"""Direct cycle spectra for the two prime examples. Integer arithmetic throughout."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def edge(g, u, v):
    return bool(g[u] >> v & 1)


def prime(g):
    # The least module containing a pair must absorb every outside distinguisher.
    whole = (1 << len(g))-1
    for i, j in combinations(range(len(g)), 2):
        closure = (1 << i) | (1 << j)
        pending = 1 << j
        while pending and closure != whole:
            bit = pending & -pending
            pending -= bit
            extra = (g[i] ^ g[bit.bit_length()-1]) & ~closure
            closure |= extra
            pending |= extra
        if closure != whole:
            return False
    return True


def spectra(g, sizes):
    """Scan the ordered blocks between successive visits to {0,1,2}."""
    n = len(g)
    counts = [0] * (n+1)
    start = 3
    blocks = []
    for size in sizes:
        B = tuple(range(start, start+size))
        assert all(edge(g, u, v) for u in range(3, start) for v in B)
        paths = Counter()
        for length in range(1, size+1):
            for w in permutations(B, length):
                if not all(edge(g, i, j) for i, j in zip(w, w[1:])):
                    continue
                paths[sum(1 << v for v in w), w[0], w[-1]] += 1
                if length >= 3 and w[0] == min(w) and edge(g, w[-1], w[0]):
                    counts[length] += 1
        blocks.append(paths)
        start += size
    assert start == n

    for k in range(1, 4):
        for subset in combinations(range(3), k):
            for perm in permutations(subset[1:]):
                root = (subset[0], *perm)
                pairs = tuple(zip(root, root[1:] + root[:1]))
                # Per gap: 0 still empty, 1 last cannot close, 2 last can close.
                dp = {((0,) * k, k): 1}
                for paths in blocks:
                    @cache
                    def fill(state):
                        local = {(0, ()): 1}
                        for j, (a, b) in enumerate(pairs):
                            choices = Counter({(0, state[j]): 1})
                            for (mask, first, last), ways in paths.items():
                                if state[j] or edge(g, a, first):
                                    choices[mask, 1+edge(g, last, b)] += ways
                            nxt = Counter()
                            for (used, status), x in local.items():
                                for (mask, tag), y in choices.items():
                                    if not (used & mask):
                                        nxt[used | mask, status + (tag,)] += x*y
                            local = nxt
                        packed = Counter()
                        for (used, status), x in local.items():
                            packed[status, used.bit_count()] += x
                        return packed

                    new = Counter()
                    for (state, length), ways in dp.items():
                        for (status, added), x in fill(state).items():
                            new[status, length+added] += x*ways
                    dp = new
                for (state, length), ways in dp.items():
                    if length >= 3 and all(tag == 2 or (tag == 0 and edge(g, a, b))
                                           for tag, (a, b) in zip(state, pairs)):
                        counts[length] += ways
    return counts


def run(n, sizes, name, index, targets):
    rows = (HERE / name).read_text().splitlines()[index]
    g = tuple(map(int, rows.split()[1:]))
    assert len(g) == n and prime(g)
    def shift(i):
        return 3*(i//3)+(i+1)%3
    for i in range(n):
        assert not edge(g, i, i) and 0 <= g[i] < 1 << n
        for j in range(n):
            assert edge(g, i, j) == edge(g, shift(i), shift(j))
            if i != j:
                assert edge(g, i, j) != edge(g, j, i)
    print('n', n, 'prime yes rotation yes')
    for j, total in targets:
        h = list(g)
        if j:
            assert edge(g, 0, j)
            h[0] ^= 1 << j
            h[j] ^= 1
        counts = spectra(h, sizes)
        assert sum(counts) == total
        label = f'0->{j}' if j else 'base'
        print(label, 'total', sum(counts), 'lengths 3 through', n, *counts[3:])
        if not j:
            base = counts
        elif j > 2:
            assert all(x < y for x, y in zip(counts[3:], base[3:]))
        else:
            assert sum(counts) > sum(base)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    run(18, [3]*5, 'score-basin-W.txt', 1,
        [(0, 188912652), (1, 188917865), (3, 131096703), (4, 130964131)])
    run(27, [6]+[3]*4+[6], 'score-basin-harden-check.txt', 0,
        [(0, 190993844628354), (1, 190993904768269), (6, 146851027174297),
         (7, 146698461879967)])
