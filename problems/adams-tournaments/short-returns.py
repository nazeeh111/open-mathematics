"""Check the separation and marked-word counts, independently of the estimates."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
records = run_path(str(root/'shore-records.py'))
orders, steps, tournament = (records[k] for k in ('orders', 'steps', 'tournament'))


def edge(g, i, j):
    return g[i] >> j & 1


def returns(g, D):
    outside = set(range(len(g)))-D
    for i in sorted(D):
        for j in sorted(D-{i}):
            for u in sorted(outside):
                if not edge(g, i, u):
                    continue
                if edge(g, u, j):
                    yield i, u, j
                for v in sorted(outside-{u}):
                    if edge(g, u, v) and edge(g, v, j):
                        yield i, u, v, j


def parts(g, D, R):
    core = D-R
    if len(core) < 2:
        return
    side = set(range(len(g)))-D-R
    before = {v for v in side if all(edge(g, v, c) for c in core)}
    after = {v for v in side if all(edge(g, c, v) for c in core)}
    assert before | after == side and not before & after
    assert all(edge(g, i, j) for i in before for j in after)


def distant(w, H, D):
    # In a mixed order with a single H-label it must be used at both ends.
    visits = [k for k, v in enumerate(w) if v in H]
    for a, b in zip(visits, visits[1:]+visits[:1]):
        segment = w[a:b+1] if b > a else w[a:]+w[:b+1]
        if any(u not in D for u in segment):
            yield segment


def scan(g, stats):
    n = len(g)
    cycles = []
    for w in orders(range(n), least=3):
        bad = {(i, j) for i, j in steps(w) if not edge(g, i, j)}
        if len(bad) <= 1:
            cycles.append((w, bad))
    for size in range(2, n+1):
        for subset in combinations(range(n), size):
            D = set(subset)
            R = set()
            packing = 0
            for w in returns(g, D):
                if R.isdisjoint(w):
                    R.update(w)
                    packing += 1
            assert len(R) <= 4*packing
            assert all(R.intersection(w) for w in returns(g, D))
            parts(g, D, R)
            stats['part-checks'] += 1
            # Compare the ordered middle condition and absence of returns.
            side = set(range(n))-D
            early = {v for v in side if all(edge(g, v, c) for c in D)}
            late = {v for v in side if all(edge(g, c, v) for c in D)}
            ordered = early | late == side and all(edge(g, i, j) for i in early for j in late)
            assert ordered == (packing == 0)
            if len(D-R) < 2:
                continue
            stats['separated'] += 1
            for H in (D, {min(D)}, D-{min(D)}):
                for w, bad in cycles:
                    if H.isdisjoint(w):
                        continue
                    words = list(distant(w, H, D))
                    for block in words:
                        if R.isdisjoint(block):
                            assert any(step in bad for step in zip(block, block[1:]))
                    assert all(sum(v in block for block in words) <= 2 for v in R)
                    assert len(words) <= 2*len(R) + len(bad)
                    stats['marked' if bad else 'actual'] += 1
                    stats['distant'] += len(words)
                    stats['equal-ends'] += sum(block[0] == block[-1] for block in words)


def main():
    for n in range(3, 6):
        stats = Counter()
        limit = 1 << (n*(n-1)//2)
        for mask in range(limit):
            scan(tournament(n, mask), stats)
        print('n', n, 'all labeled tournaments', limit,
              *[f'{k}={stats[k]}' for k in sorted(stats)])
    for g, total, changes in run_path(str(root/'dense-cuts.py'))['basins']():
        n = len(g)
        h = 6 if n == 18 else 9
        D = set(range(h))
        paths = list(returns(g, D))
        # All excursions have an arrival in one of the three root labels.
        assert all(not edge(g, z, j) for z in range(h, n) for j in range(3, h))
        assert all(w[-1] < 3 for w in paths)
        cert = [(3, 7, 0), (4, 6, 1), (5, 9, 2)] if h == 6 else [
            (3, 10, 0), (4, 9, 1), (5, 12, 2)]
        assert all(w in paths for w in cert)
        assert len({v for w in cert for v in w}) == 9
        print('basin', n, 'maximum disjoint = 3', cert,
              'two steps', sum(len(w) == 3 for w in paths),
              'three steps', sum(len(w) == 4 for w in paths))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
