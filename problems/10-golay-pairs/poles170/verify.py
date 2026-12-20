"""Replay the position lists and the exclusions for four or five nondyadic entries."""
from collections import Counter
from math import prod
from argparse import ArgumentParser
from delays import evaluation, finish, initial, projected, residual, signed
from positions import configurations, requirements
from magnitudes import label


def run(k):
    counts = Counter()
    branches = Counter()
    print("list rays signs at_one terms projection | magnitudes")
    for i, w, blocks, rel, eq in configurations(k, counts):
        rays = initial(len(w)-1, eq)
        if not rays:
            continue
        counts['positive cones'] += 1
        den = prod(t.denominator for t in w)
        tests = requirements(w, blocks)
        local = Counter()
        for word in signed(w, rel):
            local['signs'] += 1
            if not evaluation(word, den):
                continue
            if any(not evaluation(word[a:b+1], q) for a, b, q in tests):
                continue
            local['at_one'] += 1
            for cone in residual(rays, word, tests):
                local[finish(cone, word, den)] += 1
        print(i, len(rays), *(local[key] for key in ('signs', 'at_one', 'terms', 'projection')),
              '|', label(w))
        branches.update(local)
    for key, value in counts.items():
        print(key, value)
    for key in ('signs', 'at_one', 'terms', 'projection'):
        print(key, branches[key])
    print('projected support pairs', projected.cache_info().misses)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, choices=(4, 5))
    run(parser.parse_args().k)
