"""Logical operators that can affect small trit marginals in the rank-five code."""
from collections import Counter
from itertools import combinations
from five_check_code import bracket, pauli
from five_glue import logical_basis_groups, logical_subgroups


def main():
    cuts = logical_subgroups()
    code = {pauli(i,u,v) for i in range(8) for u in range(2) for v in range(2)}
    labels = set().union(*cuts.values())
    for size in range(1,5):
        counts = Counter()
        for sites in combinations(range(8),size):
            support = sum(1<<i for i in sites)
            known = set().union(*(group for mask,group in cuts.items()
                                  if mask & support == support))
            remaining = labels-known
            counts[len(remaining)] += 1
            if size == 2:
                assert len(remaining)==3
                assert all(bracket(a,b) for a,b in combinations(remaining,2))
                # Closure of the three labels modulo the stabilizer: the raw
                # representatives need not be additive in the chosen section.
                a,b,c = sorted(remaining)
                assert (a[0]^b[0]^c[0],a[1]^b[1]^c[1]) in code
        assert set(counts)=={(0,3,32,56)[size-1]}
        print('support size',size,'remaining nonidentity labels:',counts)
    bases=logical_basis_groups(labels)
    abelian=set(cuts.values())&bases
    ruled_out=[g for g in bases if any(len(g&h)==4 for h in abelian)]
    assert len(bases)==135 and len(abelian)==7 and len(ruled_out)==50
    print('two-term nonstabilizer test:',len(ruled_out),'bases,',8*len(ruled_out),'rays')


if __name__=='__main__':
    main()
