"""Finite degree ceilings from a terminal topological order."""
from itertools import combinations_with_replacement
from pathlib import Path
import runpy

source = runpy.run_path(str(Path(__file__).with_name('cut-ranges.py')))
potential = source['POTENTIAL']
floor_exp = source['exp_ceiling_floor']


def candidates(edges):
    for degrees in combinations_with_replacement(range(1,9),8):
        if sum(degrees)==edges and all(d>=i for i,d in enumerate(degrees,1)):
            yield sum(potential[d-1] for d in degrees), degrees


def main():
    for edges in range(36,47):
        scores = sorted(candidates(edges),reverse=True)
        best, sequence = scores[0]
        print('edges',edges,'best',sequence,'ceiling',floor_exp(2*best))
        if edges==46:
            print('shore pairs reaching the numerical threshold 269')
            for j,(x,a) in enumerate(scores):
                for y,b in scores[:j+1]:
                    if x+y < 11000000000000:  # exp(5.5) < 269
                        continue
                    ceiling = floor_exp(x+y)
                    if ceiling>=269:
                        print(a,b,ceiling)


if __name__ == '__main__':
    main()
