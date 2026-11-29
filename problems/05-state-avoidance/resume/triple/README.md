# Testing a three-gate explanation

Let b fix the target 0 and cycle the other n−1 states. Choose a rank-(n−2) letter a moving 0, with exactly three preimages of 0. The two other missing states are chosen in the cycle. The question tested here is whether three occurrences of a always suffice when rotations by b have **unlimited** length. This deliberately removes rotation cost to isolate the role of the singular letter.

The answer is no. At n=8 the saved transition row (5,3,2,1,0,0,0,7) needs at least four occurrences of a. Its shortest avoiding word has nine letters. The program uses 0–1 shortest paths on inverse images from {0} to the empty set, assigning cost zero to b and one to a for the occurrence count. It reruns with cost one for both letters for the ordinary distance. Merging of every state pair checks synchronization. The outer cycle and the incoming and outgoing edges at zero establish strong connectivity.

```sh
python3 gates.py | diff - results.txt
```

Each output row gives n, the number of qualifying automata among 400 seeded draws, and the greatest observed triple (minimum number of singular letters, shortest ordinary length, transition row) in lexicographic order. The two minima may be attained by different words. The obstruction concerns a proposed three-occurrence strategy. All four rows are consistent with the original 2n−2 conjecture.

This eight-state table also identifies a structural gap. The fixed point 2 and the arrow 1→3 are both outside the triple fiber {4,5,6}. They force any outer-permutation completion of the map to have a fixed point and a nontrivial cycle. Thus its cycles cannot all be cosets of the same subgroup, as required in the [block-sweep proof](local-star.md). Neither original letter is one-cluster. The seven-cycle is prime, so its invariant equivalences on the outer states are equality and the universal relation. Identifying q with an outer state would identify it with all outer states under rotations. Identifying all outer states with each other also identifies q, since a sends outer states both to q and to outer states. Consequently this example has no proper nontrivial quotient.

The [local-gate theorem](local-star.md) treats all fiber sizes in a structured subfamily. Run `python3 -B local_star_check.py` to replay the finite synchronization equivalence checks, instances with mixed cyclic orders, and the twenty-position example where an aligned schedule exceeds the conjectured budget.
