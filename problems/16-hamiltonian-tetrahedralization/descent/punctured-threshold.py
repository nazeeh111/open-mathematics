"""Bind a terminal punctured-boundary witness to the ten-point frozen obstruction."""
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[1]
example = run_path(str(root / 'degree4/pentagon_search/frozen.py'))
faces = example['hull'](tuple(example['points']))
apex, center = 'q', 'x'
omitted = frozenset('01x')
base = list(map(frozenset,'1tw 01t 04t 04x 34x 234 23x 12x 12h'.split()))
assert set(base) == {f for f in faces if apex not in f and f != omitted}
assert frozenset(('q','t','w')) & base[0] == frozenset('tw')
adj = lambda p,r: len(p&r) == 2
row = sorted((f for f in faces if apex in f),key=sorted)
walk = [frozenset('qtw')]
while len(walk)<len(row):
    walk.append(next(f for f in row if f not in walk and adj(f,walk[-1])))
assert adj(walk[0],walk[-1])
boundary = walk[::-1] + base
assert len(boundary) == len(set(boundary)) and set(boundary)==faces-{omitted}
assert all(adj(l,r) for l,r in zip(boundary,boundary[1:]))
used = {l&r for l,r in zip(boundary,boundary[1:])}
neighbors = set().union(*(f for f in row))-{apex}
assert sum(frozenset((apex,v)) not in used for v in neighbors)==1
fixed = {f|{apex} for f in faces if apex not in f and center not in f}
assert fixed == set(map(frozenset,example['fixed']))
example['check']()
print('Boundary path minus 01x:', ' '.join(''.join(sorted(f)) for f in boundary))
