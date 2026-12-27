"""Certify the count and all remaining sign checks for the single-word criterion."""
from collections import Counter
import argparse
import json

from audit_rows import powers, read, signature
from runtime import where, run


def canonical(words):
    d = {}
    for name, (flag, *x) in read(words):
        assert name == 'word' and flag in (0, 1)
        assert len(x) == 9 and sum(x) == 1 and all(t % 3 and t % 2 and abs(t) <= 21 for t in x)
        key = min(tuple(x[(b + a * j) % 9] for j in range(9))
                  for a in (1, 2, 4, 5, 7, 8) for b in range(9))
        assert key not in d
        d[key] = flag
    assert len(d) == 8048 and sum(d.values()) == 1776
    return d


def rank(x, c, odd):
    mat = []
    for s in range(1, 5):
        for d in (1, 2):
            row = [0] * 9
            for i in range(9):
                j = (i + s) % 9
                h = (c[j] - c[i])**d
                row[i] += (-1 if odd else 1) * x[j] * h
                row[j] += x[i] * h
            mat.append([a % 37 for a in row])
    pivots = {}
    for row in mat:
        for i in range(9):
            if row[i] == 0:
                continue
            if i not in pivots:
                pivots[i] = [v * pow(row[i], -1, 37) % 37 for v in row]
                break
            row = [(v - row[i] * a) % 37 for v, a in zip(row, pivots[i])]
    return len(pivots)


def check_cases(data):
    count = Counter()
    dims = Counter()
    total = Counter()
    cases = []
    for raw, r, t, first, both, early, expanded in data:
        flag, *v = raw
        x, c = v[:9], v[9:]
        assert flag in (0, 1) and len(c) == 9 and sum(x) == 1
        assert all(abs(a) <= 21 and a % 2 and a % 3 for a in x)
        assert c[0] == 0 and all(0 <= a < 37 for a in c)
        assert next(a for a in c if a) == 1 and not any(signature(x, c))
        assert (r, t) == (rank(x, c, True), rank(x, c, False))
        assert min(first, both, early, expanded) >= 0 and early <= expanded
        count[tuple(x)] += 1
        dims[r, t] += 1
        total.update(dict(enumerate((flag, first, both, early, expanded))))
        cases.append(tuple(raw))
    assert len(count) == 277 and len(set(cases)) == len(cases) == 303
    assert Counter(count.values()) == {1: 260, 2: 11, 3: 4, 4: 1, 5: 1}
    assert dims == {(8, 8): 283, (7, 8): 10, (8, 7): 7, (7, 7): 2, (6, 6): 1}
    assert [total[i] for i in range(5)] == [69, 61383, 16016860, 7092545, 205494145]
    return cases


def check_profiles(first, second, cases):
    assert canonical(first) == canonical(second)
    for prog, stats in [('centers', ('counts', [8048, 1776, 277, 303, 69, 8030, 36, 0, 0, 0])),
                        ('check_centers', ('summary', [452713778, 303, 0, 0, 0, 18, 8030]))]:
        output = list(read(run(prog, data=first)))
        assert stats in output
        assert sorted(tuple(v) for name, v in output if name == 'case') == sorted(cases)


def check_trials(data, cases, batches):
    # Both executables index their inputs starting at zero in each batch.
    for l, h in batches:
        sub = ''.join('case ' + ' '.join(map(str, v)) + '\n' for v in cases[l:h])
        a, b = (list(read(run(name, data=sub))) for name in ('words', 'check_words'))
        assert len(a) == len(b) == h-l
        for i, (p, q) in enumerate(zip(a, b)):
            _, r, t, first, both, early, expanded = data[l+i]
            assert p[0] == 'tally' and len(p[1]) == 27 and p[1][:6] == [i, early, 0, 1, first, both]
            assert q == ('checked', [i, r, t, first, both, expanded, 0])


def verify(full=False, smoke=False):
    data = json.loads((where / 'single.json').read_text())
    cases = check_cases(data)
    if full:
        primary = ''.join(run('paired', p, 'single') for p in powers)
        check_profiles(primary, run('partitions', 'single'), cases)
        check_trials(data, cases, [(0, 265), (265, 266), (266, 303)])
    elif smoke:
        check_trials(data, cases, [(0, 12), (266, 277)])
    print('single word', len(cases), 'full replay' if full else
          'recorded counts and two test batches' if smoke else 'recorded counts')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    verify(args.full, args.smoke)
