# Joining contours at leaves

[Companion preprint](../contour-leaves.pdf)

The paper gives sufficient conditions for inserting a convex polytope across a triangular facet with two end faces specified. Its matching test uses the initial two-coloring, before any flip. The main application bounds the degree only on monochromatic cycles. The general insertion problem remains open.

## Replay

Use Python 3.10 or later with its standard library. From this directory run the commands below without optimization. Each command stops at a failed assertion. The checks read only the supplied source files.

```sh
python3 -B check.py
python3 -B third.py
python3 -B many.py
python3 -B detours.py
python3 -B branching.py
python3 -B colors.py
```

A site is an integer label. A triangle is a triple of sites. In each coordinate list the label is the position starting at zero. The four inputs in `examples.py` have their stacking point at the origin, numbered immediately after the last site in printed tetrahedra. All coordinate checks use integers. The input spheres and five point sets are in `examples.py`, `third.py` and `branching.py`. The independent third-contour control lists its stacking point explicitly at label 14, away from the origin.

## What is checked

- `check.py` checks connected links, the sphere count, triangle adjacencies and the absence of separating three-cycles. For the two examples with 11 and 16 sites it reconstructs both convex hulls by supporting-plane determinants and checks general position. Every tested degree-five candidate for the original coloring misses a fully blocked triangle when changed alone. The two-site changes give paths of 19 and 28 cells. For each exchange the checker verifies a strict segment crossing, updates the current path, checks the marks and shared triangle at each step, and checks boundary incidences and total volume. The prescribed-turn counts of spanning two-factors, Hamiltonian cycles and cycles missing just one triangle on a free side are respectively `(7, 0, 12)` and `(30, 8, 26)`. For the last two counts it uses both colorings and residual matchings. It also tests a longer family through parameter 30 and the adjacent changes for two rings of lengths 4 through 16.
- `third.py` is independent of the other programs. The 14-site example of Proposition 3.5 starts with contours of lengths 4, 12 and 8. The two-column detour creates lengths 14 and 10 and keeps all contacts crossing the specified support. Keeping all eight original cells on the third cycle would permit changes to only the six-cell star at site 0. The program verifies general position on all 1,365 four-sets and reconstructs both supporting hulls. It checks 70 candidate tetrahedra by exact volume and strict segment-triangle piercings against the fixed cells. Exactly 17 remain. All 131,071 nonempty subsets are checked by the exact volume condition, with compatible pairs required. Seven fillings pass. Their sizes are 6, 7, 7, 8, 8, 8 and 9. In every case there are zero paths between the marks after putting the eight cells aside. As a separate control, it checks the number of regular-neighborhood boundaries for each color separately on all 89 mixed colorings up to reversal. They have 1 through 5 contours with multiplicities 22, 41, 19, 6 and 1.
- `many.py` constructs the pieces with a star and a path, glues the holes and checks the contour tree and disjoint supports. It tests 1, 2, 3, 4, 6 and 10 pieces. The last case has 440 sites and 20 contours. These structural tests use no coordinates.
- `detours.py` checks the two choices of base in the eight-cycle example and the ladder constructions through length 25. It verifies each path through the ladder for every allowed skipped column. The cycle counts for lengths 1 through 5 of the family on `s+10` sites are `0, 4, 0, 4, 0`. At length 1 each single deletion at site 10 gives two cycles taking the turn. For two further integer hulls it replays five choices of a skipped column and free side in the 13-site case and twelve choices of a skipped column and two free sides in the 19-site case. The replay includes choices using a free side at the end of a ladder. It tests the full resulting path in each case.
- `branching.py` checks the family on `s+23` sites by generating perfect matchings of the triangle dual. A matching gives one monochromatic edge per triangle. The absence of a branch on a monochromatic cycle means that each connected component of these edges is a tree or a cycle. The program checks the four rows below, the group of four candidates before subdivision and the twelve marked cycles after each deletion at site 23.
- `colors.py` independently generates colorings by filling one site at a time while avoiding monochromatic triangles. It fixes only one initial site, so each coloring and its complement are counted once together. It counts cycles by connectedness of both color classes. This reproduces the table and the prescribed counts on the smaller family without a matching search.

| Path length | Two-factors | Without a branch | Hamiltonian cycles | Taking the turn |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 913 | 0 | 0 | 0 |
| 2 | 1,307 | 64 | 64 | 24 |
| 3 | 1,994 | 0 | 0 | 0 |
| 5 | 4,823 | 0 | 0 | 0 |

Cycles are counted without a choice of start or direction. The proofs use the local filling and path counts in Proposition 3.5 and the finite counts in the two sections about alternating lengths and forced branches. The other checks illustrate arguments that apply without a bound on the number of sites. No input catalogue is needed to run the programs.

## Source of the 44-node example

The triangles in `branching.py` are the dual of record 427, counting from one, of [Brendan D. McKay’s catalogue of plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), file [nonham44m4.pc](https://users.cecs.anu.edu.au/~bdm/data/nonham44m4.pc). The [data](https://users.cecs.anu.edu.au/~bdm/data/) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The file used for the conversion has SHA-256 digest `d2261fc62b7bc084db847ba79cbccfc8154a1be15dad3cc3ba466ffebb48c004`.

The conversion numbers the faces starting at zero. Scan the nodes in record order and the neighbors in the supplied cyclic order. Each first unassigned directed edge starts a face. Continue at its head with the neighbor following the tail in that cyclic order. The three resulting face labels at each node form its triangle. The coloring, opening, subdivisions and counts were added for this example. The proof uses that explicit sphere and does not require the catalogue to be complete.
