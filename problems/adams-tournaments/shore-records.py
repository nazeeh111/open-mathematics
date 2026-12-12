"""Finite checks of the two-stage recording of actual cycles and gains.

No scaling or asymptotic claim is inferred from these small tournaments.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from random import Random


def orders(labels, required=(), least=1):
    """One cyclic order per orbit, permitting a singleton after contraction."""
    L = sorted(labels)
    for n in range(max(least, len(required)), len(L)+1):
        for s in combinations(L, n):
            if set(required).issubset(s):
                for tail in permutations(s[1:]):
                    yield (s[0], *tail)


def steps(w):
    return zip(w, w[1:]+w[:1])


def norm(w):
    i = w.index(min(w))
    return w[i:] + w[:i]


def test(g, h, x, B, threshold, stats):
    n = len(g)
    H, X = set(range(h)), set(range(h, h+x))
    J, labels = H-B, H|X

    def win(i, j):
        return bool((g[i] >> j) & 1)

    def free(i, j):
        return i not in X and j in J

    # Reference enumerator on original labels. An absent step encodes
    # the separate reversal of its opposite. No digon can occur.
    table = defaultdict(Counter)
    for w in orders(range(n), least=3):
        missing = tuple((i, j) for i, j in steps(w) if not win(i, j))
        if len(missing) > 1 or not any(free(i, j) for i, j in steps(w)):
            continue
        if missing and not free(*missing[0]):
            continue
        visits = tuple(i for i in w if i in labels)
        words = {}
        for i, j in steps(visits):
            start = w.index(i)
            tail = w[start+1:]+w[:start+1]
            gap = tail[:tail.index(j)]
            if gap:
                words[i] = gap
        fixed_cols = X | (B if len(words) > threshold else set())
        omit = fixed_cols-set(visits)
        fixed = {(i, j) for i, j in steps(visits)
                 if j in fixed_cols or (i in X and i not in words)}
        rec = (tuple(sorted(words.items())), tuple(sorted(omit)), tuple(sorted(fixed)))
        table[rec][w, missing] += 1

    # Reconstruct only from the record. This enumerator assigns residual
    # rows to columns on contracted nodes before expanding any words.
    for (pairs, omit, fixed), reference in table.items():
        words = dict(pairs)
        succ, pred = dict(fixed), {j: i for i, j in fixed}
        assert len(succ) == len(pred) == len(fixed)
        kept = labels-set(omit)
        paths = {}
        mandatory = set()
        for head in kept-pred.keys():
            path = [head]
            while path[-1] in succ:
                path.append(succ[path[-1]])
                assert len(set(path)) == len(path)
            paths[head] = path
            if len(path) > 1 or any(i in words for i in path):
                mandatory.add(head)
        assert sorted(i for p in paths.values() for i in p) == sorted(kept)

        def source(i):
            return words.get(i, (i,))[-1]

        for i, j in fixed:
            assert win(source(i), j) and not free(source(i), j)
        for i, word in pairs:
            assert win(i, word[0]) and all(win(a, b) for a, b in zip(word, word[1:]))
        got = Counter()
        for cycle in orders(paths, mandatory):
            residual = [(source(paths[a][-1]), b) for a, b in steps(cycle)]
            # Matrix uses first column and last row of each path.
            missing = tuple((i, j) for i, j in residual if not win(i, j))
            if len(missing) > 1 or not any(free(i, j) for i, j in residual):
                continue
            if missing and not free(*missing[0]):
                continue
            plain = [i for a in cycle for i in paths[a]]
            w = tuple(u for i in plain for u in (i, *words.get(i, ())))
            if len(w) < 3:
                stats['short-excluded'] += 1
                continue
            if len(cycle) <= 2:
                stats['contracted-'+str(len(cycle))] += 1
            assert len(set(w)) == len(w)
            got[norm(w), missing] += 1
        assert got == reference
        stats['records'] += 1
        stats['gain-only-records'] += all(mark for w, mark in got)
        for (w, missing), mult in got.items():
            assert mult == 1
            stats['gain' if missing else 'actual'] += 1
            if not missing:
                # Each word starting at an ordinary predecessor realizes
                # a distinct boundary loss. Marks opposite these arcs
                # must occur precisely at row ends.
                assert {word[0] for i, word in pairs if i in J} == {
                    j for i, j in steps(w) if i in J and j not in labels}
            elif missing[0][0] not in H:
                assert missing[0][0] in {word[-1] for i, word in pairs}
    stats['inputs'] += 1


def tournament(n, code):
    rows = [0]*n
    for r, (i, j) in enumerate(combinations(range(n), 2)):
        if (code >> r) & 1:
            i, j = j, i
        rows[i] |= 1 << j
    return rows


def main():
    rng = Random(8173)
    for n, reps in [(5, 1024), (6, 120), (7, 40), (8, 6)]:
        counts = Counter()
        for t in range(reps):
            code = t if n == 5 else rng.getrandbits(n*(n-1)//2)
            g = tournament(n, code)
            test(g, n-2, 1, {2}, 0, counts)
            test(g, n-2, 0, {0}, 1, counts)
            if n > 5:
                test(g, n-3, 1, {1}, 1, counts)
        assert counts['contracted-1'] and counts['contracted-2']
        assert counts['actual'] and counts['gain'] and counts['short-excluded']
        print('n', n, 'tournaments', reps, *[f'{k}={counts[k]}' for k in sorted(counts)])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
