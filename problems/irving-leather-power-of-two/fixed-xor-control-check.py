"""Independent three-active-women accuracy control for the general fixed-side solver."""
from itertools import combinations, permutations, product
from pathlib import Path

here=Path(__file__).resolve().parent
men=[tuple(map(int,s[:3])) for s in (here/'fixed-xor-control-three.txt').read_text().splitlines()]
choices=list(permutations(range(3)))
maxima={}
for group in combinations(men,3):
    if group in maxima:
        continue
    best=0
    for women in product(choices,repeat=3):
        stable=sum(all(women[w].index(m)>women[w].index(p.index(w))
                       for m in range(3) for w in group[m][:group[m].index(p[m])])
                   for p in choices)
        best=max(best,stable)
    maxima[group]=best
direct=max(maxima.values())
result=(here/'fixed-xor-control-three-results.txt').read_text().splitlines()
assert direct==int(result[0].split()[5])==int(result[-1].split()[1])
print('three-active-women maximum',direct,'by complete enumeration of all six bijections per subprofile')
