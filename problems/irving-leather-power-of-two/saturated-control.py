"""An order-eight all-swap, all-pairs-stable example outside two cut criteria."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
market = runpy.run_path(str(here/'splice-histories.py'))
cuts = runpy.run_path(str(here/'group-cut-test.py'))


def maximum_component(supports):
    blocks = [1<<i for i in range(8)]
    for support in supports:
        joined = sum(block for block in blocks if block & support)
        blocks = [block for block in blocks if not (block & support)] + [joined]
    return max(block.bit_count() for block in blocks)


def component_pairs(supports):
    predecessors = []
    for i, current in enumerate(supports):
        ancestors = 0
        for j, earlier in enumerate(supports[:i]):
            if earlier & current:
                ancestors |= predecessors[j] | (1<<j)
        predecessors.append(ancestors)
    histogram = Counter()
    for indices in combinations(range(len(supports)), 4):
        cut = sum(1<<i for i in indices)
        if any(predecessors[i] & cut for i in indices):
            continue
        below = 0
        for i in indices:
            below |= predecessors[i]
        left = maximum_component(s for i,s in enumerate(supports) if below >> i & 1)
        right = maximum_component(s for i,s in enumerate(supports) if predecessors[i] & cut)
        histogram[left,right] += 1
    return histogram


if __name__ == '__main__':
    rounds = [tuple(map(int,row)) for row in (here/'latin-connected.txt').read_text().splitlines()[-8:]]
    fields = (here/'gap-search-connected.txt').read_text().splitlines()[1].split()
    omitted, gaps, expected = int(fields[0]), list(map(int,fields[-1])), int(fields[-2])
    men,women = market['profile'](rounds,omitted,gaps)
    stable = cuts['stable_family'](men,women)
    assert len(stable) == expected
    print('men',men,'women',women)
    print('stable matchings',len(stable),'stable pairs',sum(len({p[i] for p in stable}) for i in range(8)))
    print('group cut',cuts['find_cut'](men,women,stable))
    print('complementary',all(men[i].index(w)+women[w].index(i)==7 for i in range(8) for w in range(8)))
    supports = market['moves'](rounds,omitted,gaps,expected)
    print('rotation lengths',dict(Counter(s.bit_count() for s in supports)))
    print('four-swap cuts by largest component on each side', sorted(component_pairs(supports).items()))
