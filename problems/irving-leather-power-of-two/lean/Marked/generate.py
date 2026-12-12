"""Regenerate literal data for the kernel checks, independent of search code."""
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
root = here.parent.parent
w = json.loads((root/'schedules/best.json').read_text())
assert w['men'] == [[i^j for j in range(8)] for i in range(8)]
assert w['women'] == [r[::-1] for r in w['men']]
cases = [tuple(map(int, line.split()[1:])) for line in
         (root/'marked-join.txt').read_text().splitlines() if line.startswith('test ')]
print('import Std\nnamespace IrvingLeather.Eight')
print('def rows : List (List Nat) := [')
print(',\n'.join('  '+str(p) for p in w['stable_matchings'])+']')
print('def tests : List (Nat × Nat × Nat × Nat × Nat) := [')
print(',\n'.join('  '+str(p) for p in cases)+']')
print('end IrvingLeather.Eight')
