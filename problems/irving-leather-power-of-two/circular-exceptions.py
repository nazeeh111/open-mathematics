"""Independent direct check of the six-person one-exception attaining path."""
from itertools import permutations
from pathlib import Path

records = Path(__file__).with_name('circular-one-free.txt').read_text().splitlines()
path = [tuple(map(int,p)) for p in records[1].split()[1:]]
n = 6
men = [list(range(i,n)) + list(range(i)) for i in range(n)]
free = list(dict.fromkeys(p[0] for p in path))
men[0] = free + [i for i in range(n) if i not in free]
women = []
for j in range(n):
    visits = list(dict.fromkeys(p.index(j) for p in path))
    women.append(visits[::-1] + [i for i in range(n) if i not in visits])
stable = [p for p in permutations(range(n)) if all(
    women[j].index(p.index(j)) < women[j].index(i)
    for i in range(n) for j in men[i][:men[i].index(p[i])])]
assert len(stable)==int(records[0].split()[1])
print('men',men,'women',women,'stable',len(stable))
