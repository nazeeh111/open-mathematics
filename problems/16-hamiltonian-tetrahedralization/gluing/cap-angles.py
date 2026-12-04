"""Try all-realization cap-cycle repairs on residual ASCII triangulations."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

from z3 import Or, Real, Solver, Sum, unsat

library = run_path(str(Path(__file__).with_name('cap-census.py')))
bits = library['bits']


def has_cycle(cells, cap, forbidden):
    """Return a checked Hamiltonian cycle with a different cap contact pair."""
    owner, = [i for i,c in enumerate(cells) if c & cap == cap]
    adjacent = [{j for j,d in enumerate(cells) if (c & d).bit_count() == 3}
                for c in cells]
    def extend(path, unused):
        last = path[-1]
        if not unused:
            if owner not in adjacent[last]:
                return False
            label = cap & cells[last] & cells[path[1]]
            if label == forbidden:
                return False
            assert label.bit_count() == 1 and len(set(path)) == len(cells)
            assert all((cells[i]&cells[j]).bit_count() == 3
                       for i,j in zip(path, path[1:]+path[:1]))
            return True
        live = unused | {last,owner}
        if any(len(adjacent[k]&live)<2 for k in unused):
            return False
        return any(extend(path+[k], unused-{k}) for k in adjacent[last]&unused)
    return extend([owner],set(range(len(cells)))-{owner})


def covering_flips(n, facets, cap, forbidden):
    for apex in range(n):
        pole = 1<<apex
        base = [f for f in facets if not f & pole]
        cells = [t|pole for t in base]
        rim = set().union(*(set(bits(t)) for t in facets if t & pole)) - {apex}
        successful = []
        for i,j in combinations(range(len(cells)),2):
            common = cells[i] & cells[j]
            if common.bit_count() != 3:
                continue
            new_edge = cells[i]^cells[j]
            if any(new_edge & c == new_edge for c in cells):
                continue
            modified = [c for k,c in enumerate(cells) if k not in (i,j)]
            modified += [new_edge | (common ^ (1<<k)) for k in bits(common)]
            if has_cycle(modified,cap,forbidden):
                successful.append((i,j,list(bits(common ^ pole))))
        if not successful:
            continue
        solver = Solver()
        angle = {}
        for i,t in enumerate(base):
            angles = []
            for v in bits(t):
                angle[i,v] = Real(f'angle_{i}_{v}')
                angles.append(angle[i,v])
            solver.add(Sum(angles)==1, *[x>0 for x in angles])
        for v in range(n):
            if v != apex:
                total = Sum([angle[i,v] for i,t in enumerate(base) if t & (1<<v)])
                solver.add(total<1 if v in rim else total==2)
        for i,j,ends in successful:
            solver.add(Or(*[angle[i,v]+angle[j,v]>=1 for v in ends]))
        if solver.check() == unsat:
            return apex,len(successful)
    return None


def check(line):
    n,facets = library['facets'](line)
    boundary = library['boundary_signatures'](facets)
    internal = library['signatures'](n,facets)
    for f,b,t in zip(facets,boundary,internal):
        for corner in bits(f):
            wanted = 1<<corner
            if wanted in b or t-{wanted}:
                continue
            result = covering_flips(n,facets,f,wanted)
            print(n,list(bits(f)),corner,result,flush=True)
            if result is None:
                raise SystemExit(1)


if __name__ == '__main__':
    for line in sys.stdin:
        check(line)
