"""Compare the combined completed shard histograms with an unsharded replay."""
from collections import Counter
from pathlib import Path
import sys

def histogram(line):
    return Counter({int(k):int(v) for k,v in (term.split(':') for term in line.split()[1:])})

reference = Path(sys.argv[1]).read_text().splitlines()
parts = Path(sys.argv[2]).read_text().splitlines()
expected = histogram(next(line for line in reference if line.startswith('histogram')))
headers = [line.split() for line in parts if line.startswith('shard ')]
n = len(headers)
assert n and all(int(h[3]) == n and h[6] == headers[0][6] for h in headers)
assert sorted(int(h[1]) for h in headers) == list(range(n))
outputs = [line for line in parts if line.startswith('complete ')]
assert len(outputs) == n and all(line.startswith('complete 1 ') for line in outputs)
actual = sum((histogram(line) for line in parts if line.startswith('histogram')), Counter())
assert actual == expected
print('independent shard outputs', n, 'completed words', sum(actual.values()), 'maximum', max(actual))
