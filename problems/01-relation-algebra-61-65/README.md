# A 21-point representation of relation algebra 61₆₅

> **Status for citation (2026-12-16).** The distance relations of the line graph of the Heawood graph, on the 21 flags of the Fano plane, give an explicit graph-theoretic description of a 21-point representation of the relation algebra 61₆₅. This representation is a Cayley coloring of the non-abelian group of order 21. A representation of 61₆₅ on the non-abelian group of order 21 was found by Peter Jipsen in the early 1990s (communicated by R. Maddux, December 2026). All 7,056 product cases pass the repository's checker and a second checker (separate code, both by the author). The existence of a representation on fewer than 27 points (Atkins, arXiv:2605.14190, gave 27) is Lean-verified in Lean 4 (RA6165.smaller_than_27, standard axioms only); the identification of the table with Atkins' 61₆₅ rests on the repository's mapping, which its checker cross-checks. The minimal number of points is not determined. This is an unrefereed preprint.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/01-relation-algebra-61-65) · Paper: [paper.pdf](paper.pdf) (blob `8e47f68`) · [Lean theorem](lean/RelationAlgebra6165.lean) · [Checker](verify.py) · [How to cite](#cite)


**27 is not minimal.** Color pairs of flags of the Fano plane by distance in the line graph of its incidence graph. The four distance classes have exactly the atom products of 61₆₅. The 21 flags give an upper bound of 21 on the minimum. Whether any base of size at most 20 works remains outside the result.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean theorem](lean/RelationAlgebra6165.lean) · [Portfolio](https://nazeeh111.github.io/research/relation-algebra-61-65/)

## Reproduce the argument

From this directory, run the following with Python 3, without optimization (the verifier uses assertions).

```sh
python3 verify.py
```

The program builds the incidence graph from the translates of the difference set {1, 2, 4} modulo 7. It computes flag distances and checks all 7,056 ordered endpoint/atom-product cases against the explicit product table, including identity. It also checks all 441 pair labels against the affine coordinates used in Lean. The six output rows give witness counts for the six unordered diversity products.

With Lean 4.19.0 installed, run:

```sh
(cd lean && lean RelationAlgebra6165.lean)
```

The theorem `RA6165.smaller_than_27` exhibits an injective map from the powerset of four atoms to relations on a base smaller than 27. It preserves Boolean operations, diagonal identity, converse and relational composition for arbitrary elements. The finite case checks use kernel reduction. Lean reports exactly `[propext, Quot.sound]` as axiom dependencies (confirmed by a clean rebuild on 16 December 2026; not a third-party check). The assignment of atom names to the published table is checked against the cited source in prose. The proof does not formalize the historical literature or a lower bound.

To replay the finite-group search or typeset the paper:

```sh
c++ -std=c++17 -O2 group_search.cpp -o group_search
python3 group_search.py ./group_search
tectonic paper.tex
```

The search tests inverse-closed subsets in selected small groups and stops when it finds the 21-element group. It imposes left-translation symmetry. Its negative cases concern only the tested family. The positive witness can be checked independently of the search by either verification route above.

A second construction was found in a search over two equal cyclic orbits. Run `c++ -std=c++17 -O2 bicirculant.cpp -o bicirculant && ./bicirculant 12` to obtain `12 584 3 2050`. The color-1 graph on two copies of the residues modulo 12 has within-layer differences {3, 6, 9} and {1, 11}, respectively, and cross-layer differences {0, 1} from the first to the second. Color 2 consists of distinct nonneighbors with a common neighbor and color 3 of the remaining distinct pairs. This 24-point witness is supplementary. The paper and formal theorem use the smaller 21-point witness.

## Status and attribution, 29 November 2026

Before starting the searches, we checked Atkins’s version history, the question as stated, and searches for the algebra number, finite representation spectrum and the 27-point bound. Before publication we repeated the check using the 21-point graph, the group of order 21 and the flag-graph terminology. That search did not find Jipsen's earlier representation on the group of order 21, which R. Maddux pointed out in December 2026. The search is a dated account of the sources found and makes no priority claim.

- Atkins gives the 27-point Hamming representation, mentions an earlier 84-point construction, and poses the question. His Table 1 omits only the diversity cycle cbb. Our distances 1, 2, 3 denote his atoms b, a, c. [Atkins, §§1, 6–7](https://arxiv.org/html/2605.14190v1)
- Table 5 of the 2026 ICALP classification independently gives the same cycle table. In Jipsen’s earlier numbering, the matching row up to atom permutation is symmetric row 57. Using its row 61 changes the problem. [ICALP, Table 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.168/LIPIcs.ICALP.2026.168.html) · [Jipsen catalogue](https://www1.chapman.edu/~jipsen/gap/ramaddux.html)
- The graph and its Cayley description on the group of order 21 are previously published. A representation of 61₆₅ on that group was found earlier by Peter Jipsen (early 1990s; communicated by R. Maddux, December 2026). The contribution here is the description of such a representation through the distance relations of the Heawood line graph, the complete intersection-number table, reproducible computer-checked certificates and a Lean formalization of existence on fewer than 27 points. [Abdollahi, van Dam and Jazaeri, Example 5.7](https://doi.org/10.1007/s10623-016-0209-4)

The existence of a representation on fewer than 27 points is Lean-verified in Lean 4 (RA6165.smaller_than_27, standard axioms only); the identification of the table with Atkins' 61₆₅ rests on the repository's mapping, which its checker cross-checks. The construction is computer-checked: all 7,056 product cases, rechecked with separate code (not a third-party check). This is a repository and GitHub Pages research note. No journal or conference submission or peer review is claimed.

## Cite

```bibtex
@misc{AbdulHadi2026RelationAlgebra61,
  author       = {Nazeeh Abdul-Hadi},
  title        = {A 21-point representation of the relation algebra $61_{65}$},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/01-relation-algebra-61-65}
}
```
