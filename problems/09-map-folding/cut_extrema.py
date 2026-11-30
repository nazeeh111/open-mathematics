"""Test whether an AC-pruned strip pair always has a merge at domain extrema."""
from itertools import product

from cut_merge import check_order, cut_constraints, prune_domains
from strip_join import hinges

N = 9
UPPER = (0,6,7,16,17,8,15,1,4,13,10,11,12,3,2,9,14,5)
LOWER = (24,26,25,16,17,15,22,13,10,11,12,21,20,19,18,9,14,23)
WITNESS = (13,13,13,13,9,17,2,2,2)


def full_merge(cuts):
    order = list(UPPER)
    cells = [v for v in LOWER if v >= 2*N]
    positions = [cuts[v-2*N] for v in cells]
    if positions != sorted(positions):
        return False
    for offset,(cut,v) in enumerate(zip(positions,cells)):
        order.insert(cut+offset,v)
    if tuple(v for v in order if v >= N) != LOWER:
        return False
    try:
        check_order(order,range(3*N),list(hinges(3,N)))
    except ValueError:
        return False
    return True


def main():
    domains,_,graph,compatible = cut_constraints(N,UPPER,LOWER)
    assert prune_domains(domains,graph,compatible)
    assert full_merge(WITNESS)
    print('AC domains in physical column order:')
    for j in range(N):
        print(j,list(domains[j]))
    extrema = [(min(domains[j]),max(domains[j])) for j in range(N)]
    assert all(lo < hi for lo,hi in extrema)
    assert not any(full_merge(cuts) for cuts in product(*extrema))
    print('Every one of the 512 extrema choices fails the full-stack check.')


if __name__ == '__main__':
    main()
