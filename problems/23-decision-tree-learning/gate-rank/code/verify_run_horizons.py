"""Test the distinct horizons for list replay and whole symmetry runs."""
from collections import Counter
from itertools import combinations
from fractions import Fraction

import guards
import slot_search as ss
from trees import demand
from verify_pair_votes import emit


def main():
    # One interchangeability class. Each of its slots is a three-bit OR.
    slots = {1 << j: ss.direct(((1 << j, 1), (2 << j, 1), (4 << j, None)))
             for j in (0, 3, 6)}
    prime = tuple(i | j for i, j in combinations(slots, 2))
    for horizon in (1, 2, 3):
        plan = guards.symmetric((prime, prime), slots, horizon, Counter())
        paths = guards.profile(plan)
        seen = Counter()
        complete = 0
        for x in range(1 << 9):
            node = plan.root
            used = 0
            while isinstance(node, ss.Action):
                i = node.source
                demand(i.bit_count() == 1 and not (used & i), 'repeated probe')
                used |= i
                node = node.right if x & i else node.left
            length = used.bit_count()
            if node is None:
                demand(length >= horizon, 'interruption too soon')
            else:
                value = int(sum(bool((7 << j) & x) for j in (0, 3, 6)) >= 2)
                demand(node == value, 'incorrect return')
                complete += 1
            seen[(2 if node is None else node, length)] += 1
        counts = {k: v << (9-k[1]) for k, v in paths.items()}
        demand(seen == counts and sum(counts.values()) == 512, 'expanded mass')
        rejected = guards.cutoff(plan, 9, horizon, Fraction(1, 1024))
        demand(rejected is None, 'unjustified exact answer at this raw depth')
        if horizon == 1:
            demand(paths == {(2, 1): 1, (2, 2): 1, (2, 3): 2}, 'first whole run')
        if horizon == 3:
            demand(complete == 512, 'incomplete final run')
        emit(moves=horizon, inputs=sum(seen.values()), completed=complete,
             paths=sorted((b, d, cnt) for (b, d), cnt in paths.items()))


if __name__ == '__main__':
    main()
