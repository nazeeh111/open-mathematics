"""Intersect certified rank classes at each stable-pair budget."""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
def rows(name):
    text = (here/name).read_text()
    return {int(rank): list(map(int, values.split()))
            for rank, values in re.findall(r'^Rank (\d+) by stable-pair budgets 8 through 64: (.*)$', text, re.M)}

bounds = rows('rank-three-exact.txt')
bounds.update(rows('rank-survivors.txt'))
if (here / 'canonical-survivors.txt').exists() or len(sys.argv)>1:
    additional = rows(sys.argv[1] if len(sys.argv)>1 else 'canonical-survivors.txt')
    for rank, row in additional.items():
        bounds[rank] = [min(x,y) for x,y in zip(bounds[rank],row,strict=True)]
text=(here/'paired-survivor-chain.txt').read_text()
for rank, values in re.findall(r'^rank (\d+) upper .*\nstable-pair budgets 8 through 64: (.*)$',text,re.M):
    b = list(map(int,values.split()))
    bounds[int(rank)] = [min(x,y) for x,y in zip(bounds[int(rank)],b,strict=True)]
unrestricted = {int(e):int(v) for e,v in re.findall(r'^(\d+) (\d+)$',(here/'aligned-tail.txt').read_text(),re.M)}
assert set(bounds) == set(range(3,9)) and all(len(row)==57 for row in bounds.values())
for e in range(8,65):
    # At rank r the r advances and last full cut account for ≥4r+8 changes.
    high = [m for r,m in ((9,230),(10,250),(11,254),(12,268)) if e>=16+4*r]
    cap = max(252,*high,*(row[e-8] for row in bounds.values()))
    print(e,min(cap,unrestricted[e]))
