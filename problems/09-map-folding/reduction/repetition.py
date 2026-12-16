"""Exact check of the repeated-pass certificates beyond the C++ size limit.

A seed has three copies of D. To use d = 2q+1 copies, repeat its first
two passes q times and keep the final pass and its outgoing join.
Every possible violation in an order uses at most four cells. For q>4
some two-pass copy misses all those cells. Delete it, keeping the bad
hinges and their order. Thus checking q=4 suffices for all q>=4. The
width inequality is tested separately on the actual arbitrary integers.
"""

import json
from padding import padding
from promises import Construction, check_overlap, replay, reverse_cut
from reduce_map import Formula, Map
from switches import Family, all_triples


def expand(data, q):
    """Read seed labels and permutations, without access to their generator."""
    if type(q) != int or q < 1:
        raise ValueError('expected a positive number of pairs')
    m = data['n']
    lo, end = data['overlap']
    w, rem = divmod(end-lo, 3)
    assert not rem and w > 0 and w % 2 == lo % 2 == 0
    assert 0 < lo < end < data['cut'] < m
    assert 2*m+end <= min(data['exceptional']) < max(data['exceptional']) < 3*m
    inc = (2*q-2)*w
    n = m + inc
    ll = data['labels']
    bits = []
    for r in range(3):
        stride = 2 if r < 2 else 1
        row = r*(2*m-1)
        i, j = row+stride*lo, row+stride*(lo+2*w)
        bits.extend((ll[row:i], ll[i:j]*q, ll[j:row+stride*m-1]))

    def convert(word):
        def arm(x):
            return (x % m-lo)//w if lo <= x % m < end else -1

        def aligned(x):
            r, c = divmod(x, m)
            a, b = divmod(c-lo, w)
            return r, w-1-b if a == 1 else b

        i = 0
        while i < len(word):
            a = arm(word[i])
            if a == -1:
                r, c = divmod(word[i], m)
                yield r*n + c + (inc if c >= end else 0)
                i += 1
                continue
            assert a in (0, 2)
            step = 1 if a == 0 else -1
            j = i
            while j < len(word) and arm(word[j]) == a:
                j += 1
            group = list(map(aligned, word[i:j]))
            assert len(group) in (1, 3)
            for branch in range(a, a+3*step, step):
                for cell in group:
                    assert arm(word[i]) == branch and aligned(word[i]) == cell
                    i += 1
            for branch in (range(2*q+1) if step == 1 else range(2*q, -1, -1)):
                for r, col in group:
                    yield r*n + lo + w*branch + (col if branch % 2 == 0 else w-1-col)

    result = dict(n=n, overlap=[lo, end+inc], cut=data['cut']+inc,
                  exceptional=[id_+3*inc for id_ in data['exceptional']],
                  labels=''.join(bits))
    for name in ('order', 'alternate', 'prefix', 'suffix'):
        result[name] = list(convert(data[name]))
    return result


def family():
    # A fixed pair of contradictory unit clauses, each with its own
    # selector and helper. There are four switch states.
    f = Family(1, all_triples(1))
    plans = [padding(f.formula, k) for k in (2, 3, 5)]
    base = None
    for mask in range(4):
        selected = {j+1 for j in range(2) if mask >> j & 1}
        case = Construction(f.formula, 3, selected)
        grid = Map(case.strip)
        seed = case.certificates()
        if base is None:
            base = seed
        for key in ('n', 'overlap', 'suffix', 'cut', 'exceptional'):
            assert base[key] == seed[key]
        changed = base['labels']
        for name in selected:
            for i in (7, 8):
                col = grid.bases[10*(name-1)+i]
                assert col < seed['overlap'][0]
                changed = reverse_cut(changed, seed['n'], col)
        assert changed == seed['labels']
        assert sum(a != b for a, b in zip(changed, base['labels'])) == 6*len(selected)

        # The raw data, including the exceptional edge and the changed cut,
        # determine the new instances. Check against a fresh direct lift.
        assert expand(seed, 1) == seed
        nine = expand(seed, 4)
        trial = Construction(f.formula, 9, selected)
        assert nine == trial.certificates()
        hits = replay(nine)
        assert hits == 2*trial.strip.size
        for plan in plans:
            lo = seed['overlap'][0]
            q, rem = divmod(plan['gap']-1, 2)
            delta = 2*(q-1)*plan['pass_width']
            assert not rem and q >= 4 and plan['n'] == seed['n'] + delta
            assert plan['overlap'] == seed['overlap'][1] + delta - lo
            check_overlap(plan['n'], lo, lo+plan['overlap'], plan['k'])
        print('Mask', mask, 'checked at nine passes, width', nine['n'],
              'with', hits, 'exceptional crossings.', flush=True)
    for p in plans:
        print(json.dumps(p, sort_keys=True))
    print('All four settings passed the four-copy check and exact padding inequalities.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    family()
