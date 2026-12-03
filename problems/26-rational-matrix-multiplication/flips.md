# Flip-graph obstruction for the published 48-term scheme

Starting from `baseline48.json`, a path of ordinary flips, reductions and two-term plus transitions must pass through a scheme with at least 50 terms before it can reach 47. The obstruction concerns this starting decomposition and these moves.

For a flip, two summands have the same projective factor in one mode and the move takes linear combinations in their other modes. A reduction combines a group with a shared projective factor, using a dependence among factors in another mode. A two-term plus transition splits one factor of a term to match a factor of the other term, then flips. These moves preserve the tensor sum of the terms they touch and keep the resulting factors in the span of those terms' factors in each mode. [Flip Graphs for Matrix Multiplication](https://arxiv.org/abs/2212.01175), [Flip Graphs with Symmetry and New Matrix Multiplication Schemes](https://wrap.warwick.ac.uk/id/eprint/191589/)

## Exact certificate

- The 48 factors in each mode are pairwise nonproportional. Every initial flip or reduction would require a shared projective factor, so a path starts with a plus transition.
- The left mode has exactly 16 collinear triples of projective factors, which partition the 48 slots. The right and output modes have none. The script enumerates all triples using exact integer determinant identities.
- The three mode-wise spans of each triple have dimensions 2, 3, and 3. Each excludes every outside factor in its own mode. The script certifies the required lower bounds by elimination modulo 101 on primitive integer vectors. The exact left-mode relation supplies its upper bound of 2.
- If the initiating pair lies in different triples, its mode-wise spans contain none of the other baseline factors, by the exhaustive collinearity check. If its two slots lie in the same triple, its mode-wise spans are contained in that triple's certified spans.

After one plus transition, the slot count is 49. Until a return to 48, the cap allows only flips and reductions. For a pair from different triples, the outside factors initially share no projective class with the altered terms, and every later altered factor remains in its respective pair span. Thus the pair's subtensor evolves in isolation. For a pair in the same triple, the analogous invariant holds for the triple's spans and protects every term outside that triple throughout the excursion.

The original pair has Kruskal ranks 2, 2, and 2. The original triple has Kruskal ranks 2, 3, and 3. In each case their sum meets the `2r + 2` threshold, so the local tensor has rank equal to the number of original slots and a unique minimal decomposition up to order and factor rescaling. With all outside slots fixed, a reduction below 48 would violate the local rank. A return to 48 therefore restores the original terms. The argument applies inductively to successive excursions. [Kruskal's rank and uniqueness theorem](https://doi.org/10.1016/0024-3795%2877%2990069-6)

## Rational search

Run `python3 flips.py` beside the fixture. The search considers each of the 48 ways to split a factor into the other two factors on its projective line, followed by bounded random walks using rational shears and pair merges that share two factors. With seed 26, four restarts per split and at most 200 steps per restart, it took 17,729 transitions, recorded 15,703 distinct 49-term schemes under factor rescaling and term permutation, and reduced to 48 on 104 occasions. All reductions yielded the baseline and its tensor was verified exactly. The search samples a subset of the moves covered by the certificate.

The higher-cap runs start with the same 48 splits. Every 16 steps below the cap, they try a plus transition between a changed term and a surviving baseline term. The split places one of the changed term's factors in the projective class of the surviving factor, and a flip on that class mixes the terms. Both runs used seed 26, rational shears, and early termination at a state without an eligible flip or with a primitive integer coordinate or a scale numerator larger than 128 bits.

| Command | Flip or merge transitions | Additional plus transitions | Visits at the cap | Reductions to 48 | Minimum |
| --- | ---: | ---: | ---: | ---: | ---: |
| `python3 flips.py --peak 50 --steps 80 --restarts 2` | 7,230 | 116 | 7,002 | 6 | 48 |
| `python3 flips.py --peak 51 --steps 200 --restarts 3` | 27,627 | 325 | 24,787 | 6 | 48 |

The visits count states with multiplicity. Every reduction to 48 returned the baseline up to factor rescaling and term permutation.
