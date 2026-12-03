"""Lift the certified 157-cell cycle and audit the disjoint expanded fragments."""
import json
from itertools import permutations
from pathlib import Path

root = Path(__file__).resolve().parent
data = json.loads((root.parent/'hard-instance/polytope.json').read_text())
faces = list(map(frozenset, data['facets']))
order = list(map(frozenset, json.loads((root/'cycle.json').read_text())))
boundary = set()
for i, face in enumerate(faces):
    tip = 84+i
    pos, = [j for j,t in enumerate(order) if face <= t]
    old = order[pos]
    before, after = order[pos-1], order[(pos+1)%len(order)]
    cells = [old.difference({v}) | {tip} for v in sorted(face)]
    path = next(p for p in permutations(cells)
                if len(before & p[0]) == len(after & p[-1]) == 3)
    order[pos:pos+1] = path
    boundary.update(face.difference({v}) | {tip} for v in face)
assert len(order) == len(set(order)) == 485
assert all(len(s&t)==3 for s,t in zip(order,order[1:]+order[:1]))
from collections import Counter
counts = Counter(t-{v} for t in order for v in t)
assert set(counts.values()) == {1,2}
assert {f for f,n in counts.items() if n==1} == boundary
fragments = [{f for f in boundary if any(84+41*k+4 <= v < 84+41*k+41 for v in f)}
             for k in range(4)]
assert all(len(p)==111 for p in fragments)
assert len(boundary)==492
assert all(sum(any(v in f for f in p) for p in fragments)<=1 for v in range(248))
print('248 vertices, 164 unique transversal tips, 4 disjoint 111-triangle fragments, 485-cell cycle')
