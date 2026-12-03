"""Verify the table by generating partner histories from absolute labels."""
from itertools import permutations
from pathlib import Path

edges = [(i,j) for i in range(4) for j in range(4) if i != j]
cycles = [c for k in range(2,5) for c in permutations(range(4),k) if c[0]==min(c)]
attained = set()


def visit(row, used):
    attained.add(sum(1<<k for k,e in enumerate(edges) if e in used))
    for c in cycles:
        after = row.copy()
        for i,j in zip(c,c[1:]+c[:1]):
            after[i] = row[j]
        added = {(i,after[i]) for i in c}
        if added.isdisjoint(used):
            visit(after,used | added)


visit(list(range(4)),{(i,i) for i in range(4)})
bits = Path(__file__).with_name('saturation-small.txt').read_text().strip()
assert len(bits)==4096 and {i for i,b in enumerate(bits) if b=='1'}==attained
print(len(attained), 'attainable edge sets among',len(bits))
