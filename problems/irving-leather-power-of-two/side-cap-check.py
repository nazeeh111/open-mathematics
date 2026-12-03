"""Verify oriented prefix bounds on all full cuts of the archived braid words."""
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
cuts = runpy.run_path(str(here / 'aligned-tail-check.py'))['antichains']
table = {}
for line in (here / 'side-cap.txt').read_text().splitlines():
    data = list(map(int, line.split()))
    assert len(data) == 55
    table[tuple(data[:6])] = data[6:]


def counts(word):
    b = [1]*256
    for x in word:
        b = [b[s & ~x] + (b[s] if not x & ~s else 0) for s in range(256)]
    return b


checked = 0
for line in (here / 'braid-splice-histories.txt').read_text().splitlines():
    words = list(map(int, line.split()[2:]))
    real = counts(words)[255]
    for cut, head, tail in cuts(words):
        pairs = sorted(x for i,x in enumerate(words) if cut >> i & 1)
        domains = [sum(p for i,p in enumerate(pairs) if m >> i & 1) for m in range(16)]
        for indices, order in ((head, range(len(words))), (tail, reversed(range(len(words))))):
            prefix = [words[i] for i in order if indices >> i & 1]
            F = counts(prefix)
            local = [F[d] for d in domains]
            key = tuple(local[m]-1 for m in (3,5,9,6,10,12))
            assert sum(local) + table[key][48-2*len(prefix)] >= real
            checked += 1
print('oriented full cuts checked', checked)
