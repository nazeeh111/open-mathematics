"""Run the seven-term census with a compiled seven.cpp enumerator."""
import collections
import json
import math
import random
import subprocess
import sys
from pathlib import Path

from local_rank import koszul_rank, mod3, pack


def main(executable):
    terms = json.loads(Path(__file__).with_name('baseline48.json').read_text())
    axes = [[[mod3(x) for x in v] for v in axis] for axis in zip(*terms)]
    pairs = [pack(axes[a][i]) for i in range(len(terms)) for a in range(3)]
    source = ''.join(f'{one} {two}\n' for one, two in pairs)
    census = subprocess.run([executable], input=source, text=True, check=True,
                            stdout=subprocess.PIPE)
    counts = collections.Counter()
    failures = []
    seen = set()
    for line in census.stdout.splitlines():
        subset = list(map(int, line.split()))
        assert len(subset) == 7 and subset == sorted(set(subset))
        assert 0 <= subset[0] and subset[-1] < 48
        key = tuple(subset)
        assert key not in seen
        seen.add(key)
        rng = random.Random(sum(1 << i for i in subset))
        for attempt in range(120):
            projection = [[rng.randrange(3) for _ in range(16)] for _ in range(3)]
            score = koszul_rank(axes, subset, attempt % 3, projection)
            if score >= 13:
                counts[score] += 1
                break
        else:
            failures.append(subset)
    print('Seven-element subsets:', math.comb(48, 7))
    print('Koszul certificates by rank:', sorted(counts.items()))
    print('Uncertified:', len(failures), failures[:20])
    assert sum(counts.values()) + len(failures) == 4240
    assert not failures


if __name__ == '__main__':
    main(sys.argv[1])
