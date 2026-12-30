"""Check the two graphs and highlighted order in contacts.tex, without geometry libraries."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without -O.")

cells = dict(zip("uvwUVW", map(set, "ABCb ABDb BCDb ABCd ABDc BCDa".split())))
pairs = ("AC", "AD", "CD", "AB", "BD", "BC")
marks = {str(i): [set(pair + v.lower()) for v in "ABCD" if v not in pair]
         for i, pair in enumerate(pairs, 1)}
edges = {frozenset([v, w]) for (v,a), (w,b) in combinations(cells.items(), 2)
         if len(a & b) == 3}
for m, fs in marks.items():
    for f in fs:
        owner, = [v for v, c in cells.items() if f <= c]
        edges.add(frozenset([m, owner]))

src = (Path(__file__).parent/"contacts.tex").read_text()
draw = re.findall(r"\\draw\[(?:muted|route)[^\]]*\]\s*([^;]+);", src)
assert len(draw) == 3
def links(line):
    return {frozenset(q) for q in re.findall(r"\((.)\)(?=--\((.)\))", line)}
assert links(draw[0]) | links(draw[1]) == edges
remain = {e for e in edges if "3" not in e}
assert remain == links(draw[0])
order = re.findall(r"\((.)\)", draw[2])
assert len(order) == len(set(order)) == 11 and set(order) == (set(cells)|set(marks))-{"3"}
assert len(links(draw[2])) == 10 and links(draw[2]) <= remain
assert sum(min(2, sum(frozenset([k,i]) in edges for i in marks)) for k in cells) == 9

@lru_cache(None)
def count(last, left):
    if not left:
        return 1
    return sum(count(i, left-{i}) for i in left if frozenset([i,last]) in edges)

for removed in ["", *marks]:
    nodes = frozenset([*cells, *marks]) - {removed}
    total = sum(count(i, nodes-{i}) for i in nodes)
    assert (total > 0) == bool(removed)
print("All six single omissions work. The full graph fails. The pictured order uses ten edges.")
