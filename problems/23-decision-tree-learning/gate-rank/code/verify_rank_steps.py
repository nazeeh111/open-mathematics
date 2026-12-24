"""Adversarial checks for branches rarely entered by the small exhaustive sweep."""
from json import dumps

from rank_lifts import search_sign
from trees import demand, leaves, predict, summary


def targeted():
    # The first test uses a one-element signature family at a majority.
    # The second tests a witnessed repair at a hard rank-zero branch.
    # A raw zero branch is visited first, so polarity changes search order.
    for n, v, good, rank, event, b in [
            (3, 232, {3}, 1, 'subset_hits', 1),
            (3, 232, {5}, 1, 'subset_hits', 0),
            (4, 63680, set(), 2, 'repairs', 1),
            (4, 60128, set(), 2, 'repairs', 0)]:
        full = (1 << n)-1
        val = lambda x: (v >> x) & 1
        def ask(x):
            return val(x) if b else 1-val(full ^ x)
        st = {}
        z = search_sign(full, full, 0, b, ask, lambda _, u: u in good,
                        lambda _: range(1 << n), n, n, 10, rank, st)
        demand(st.get(event, 0) and st.get('separations', 0), 'untested rank step')
        if event == 'repairs':
            demand(z[0] == 'terms' and all(predict(z[1], x) == ask(x)
                                            for x in range(1 << n)), 'repair')
            summary(z[1])
        else:
            demand(z[0] == 'hit', 'missed subset witness')
        print(dumps(dict(case=event, favorable_table=v, b=b, stats=st),
                    sort_keys=True), flush=True)
    # No enumeration of the 260-bit cube. A one-sided rank-one comparator
    # has 260 positive leaves. Only a short initial segment needs to be found.
    full = (1 << 260)-1
    st = {}
    z = search_sign(full, full, 0, 1, lambda x: int(x != 0), lambda *_: False,
                    None, 17, 18, 260, 1, st)
    demand(z[0] == 'terms' and summary(z[1]) == (19, 18), 'cutoff')
    wrong = 0
    for mask, ones, label in leaves(z[1]):
        ways = 1 << (260-mask.bit_count())
        wrong += int(not ones) if label else ways-int(not ones)
    demand(wrong == (1 << 242)-1, 'wrong mass on the actual cube')
    print(dumps(dict(case='rank_cutoff', n=260, result=[19, 18], stats=st,
                     wrong=str(wrong)), sort_keys=True), flush=True)
    # Shorter-than-prescribed diagnostic term limit to exercise long cones
    # and an uncovered short prime on separate anchor completions.
    full = 15
    st = {}
    oracle = lambda x: int(x & 14 == 14 or x & 1)
    z = search_sign(full, full, 0, 1, oracle, lambda *_: False, lambda _: range(16),
                    1, 8, 1, 1, st)
    demand(st['scans'] >= 1 and z[0] == 'terms' and summary(z[1]) == (2, 1),
           'anchor fallback')
    demand(sum(predict(z[1], x) != oracle(x) for x in range(16)) == 1, 'long cone')
    print(dumps(dict(case='scan', stats=st), sort_keys=True), flush=True)


if __name__ == '__main__':
    targeted()
