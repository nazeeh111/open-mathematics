"""Check a Hamiltonian icosahedral fixture outside the sparse-edge hypotheses."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
tools = run_path(str(HERE.parent/'transversals/search/verify.py'))
g = tools['Geometry'](tuple(range(12)))
bits = tools['bits']
edges = {e for f in g.hull for e in combinations(f,2)}
triangles = {f for f in combinations(g.labels,3) if all(e in edges for e in combinations(f,2))}
assert triangles == g.hull and all(sum(i in e for e in edges)==5 for i in g.labels)

@lru_cache(maxsize=400000)
def completions(eligible,exposed):
    if not exposed:
        return 1, 0
    count = 0
    least = None
    for i in bits(g.choices(eligible,exposed)):
        number, extra = completions(eligible & g.compat[i],exposed ^ g.interior[i])
        count += number
        if number and (least is None or extra+1 < least):
            least = extra+1
    return count, least

total = 0
minimum = None
for i in range(len(g.cells)):
    ways,more = completions(g.compat[i] & ~((1 << (i+1))-1), g.interior[i])
    total += ways
    if ways and (minimum is None or more+1 < minimum):
        minimum = more+1
assert total==538344 and minimum > len(g.labels)-1
print(f"{total} triangulations; minimum {minimum} cells, {minimum-len(g.labels)+3} interior edges")
print(f"{len(g.path_witness())}-cell Hamiltonian pulling path")
