"""Validate the coverage of the two exhaustive searches from the input alone.

In addition to checking all job names and totals, independently predict the
number of visited leaves for EACH job, including all four or eight masks.
No search outputs are used to compute these predictions.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from sys import argv

from field_check import check as validate_field, require

CHOICES = [Counter() for _ in range(19)]
for column in product((-3,-1,1,3), repeat=3):
    CHOICES[sum(column)+9][sum(abs(t)==3 for t in column)] += 1


@cache
def split(sizes):
    all_size = prod(sizes)
    def score(subset):
        left = prod(sizes[i] for i in subset)
        return (all_size // left if left*left <= all_size else all_size+1,
                sum(1 << i for i in subset))
    return min(combinations(range(12),6), key=score)


def predict(a, y):
    choices = [CHOICES[v+9] for v in y]
    sizes = tuple(sum(h.values()) for h in choices)
    left = split(sizes)
    right = sorted(set(range(12)) - set(left))
    # The only pruning on the first side uses bounds on the sum of
    # multiplicities of 3. A permitted final count passes every prefix test.
    want = 18-3*sum(abs(u)==3 for u in a)
    lower = want-sum(max(choices[j]) for j in right)
    upper = want-sum(min(choices[j]) for j in right)
    histogram = {0:1}
    for i in left:
        h = Counter()
        for k, m in histogram.items():
            for d, n in choices[i].items():
                h[k+d] += m*n
        histogram = h
    first = sum(m for k,m in histogram.items() if lower <= k <= upper)
    second = prod(sizes[j] for j in right)
    # The other program does not prune. It splits on alternating cosets.
    alt = prod(sizes[::2]) + prod(sizes[1::2])
    return (4*first, 4*second), (8*alt,)


def inputs(path):
    validate_field(path)
    expected = {}
    for line in Path(path).read_text().splitlines():
        row = tuple(map(int,line.split()))
        expected[row[:2]] = predict(row[2:14], row[14:26])
    require(len(expected)==120, "job count")
    return expected


def ledger(lines, expected, method):
    second = int(method == 'recheck')
    seen = set()
    sums = [0]*(3-second)
    for line in lines:
        row = line.split()
        require(len(row)==7-second and row[0]==method, "bad log record")
        k = tuple(map(int,row[1:3]))
        require(k in expected and k not in seen, f"duplicate or unknown job {k}")
        seen.add(k)
        numbers = tuple(map(int,row[3:]))
        require(numbers[:-2]==expected[k][second], f"half counts at {k}")
        require(numbers[-1]==0 and numbers[-2]>=0, f"unexpected result at {k}")
        sums = [x+y for x,y in zip(sums,numbers)]
    require(seen==set(expected), f"incomplete {method} log, missing {sorted(set(expected)-seen)}")
    return sums


def verify(directory):
    path = Path(directory)
    expected = inputs(path/'jobs.txt')
    for name, masks in [('job',4),('recheck',8)]:
        lines = (path/(name+'.txt')).read_text().splitlines()
        counts = ledger(lines,expected,name)
        if name=='job':
            require(counts==[219780076,307303936,1770], "primary totals")
        print(name, len(lines), "jobs", masks*len(lines), "masks", *counts, "zero survivors")
        # Controls. A lost job, duplicate record, wrong visit count or recorded
        # solution must never be accepted as a completed negative search.
        altered = lines[0].split()
        altered[3] = str(1+int(altered[3]))
        for bad in (lines[:-1], lines+[lines[-1]], [' '.join(altered)]+lines[1:],
                    lines[:-1]+[lines[-1][:-1]+'1']):
            try:
                ledger(bad,expected,name)
            except ValueError:
                continue
            raise RuntimeError('damaged ledger passed')
    print("all eight damaged logs rejected")


if __name__=="__main__":
    verify(argv[1] if len(argv)>1 else Path(__file__).resolve().parents[1]/'evidence')
