# Restrictions in dimension fifteen over F₅

**Where the reduction leads.** [Theorem 2.1](../graded.pdf#page=3) proves the extra-form statement in all ranks, including 11 and 12. The [Lean proof over the five-element field](../complete/ListTheorem.lean) makes no assumption about smaller dimensions. [Wang and Yang’s Corollary 10](https://hexagonmath.org/pdf/2612.08926v2#page=12) gives the unrestricted result for matrices. The earlier reduction below explains why those particular ranks arose.

**Why the table fails.** Split fifteen columns into two groups according to weight. At most 56 pairs can cross, yet one set of weights in the saved table gives more than 85. The [short proof and exact replay](pair-cuts.md) also give a second contradiction on the other side of the table. [Try every group size](https://nazeeh111.github.io/research/nowhere-zero/#fifteen).

**The [distance-eight proof](../small-covers/distance.md) now excludes order-fifteen failures.** This page gives the reduction used in that proof. Assume for contradiction there is an order-fifteen counterexample. The [dimension-fourteen theorem](../dimension14/README.md) makes it least-dimensional. The labelled evaluation code C is the graph of A and the dual D is the code of dependencies between labels. The counts below concern inclusion-minimal dependent sets of labels, called circuits.

## Five-element circuits

With W₁₅,₁₅=0, the order-fourteen proof supplies the shell margins, split MacWilliams transform, endpoint and mixed-word incidence equations, and transposed submatrix inventory identities at n=15. Its geometric profile restrictions are dimension-independent for a least counterexample. The endpoint and mixed-weight cells of the primal graph start at weights six and five respectively. For the dual graph they start at four and three. Consequently profiles violating these lower weights have zero multiplicity. With these hypotheses the same residual-coefficient test as in the preceding proof gives

$$V_{1,4}+V_{2,3} \ge 10750132276210048552160/100000000000000000000,\qquad V_{2,3} \ge 8505544553685807882932/100000000000000000000.$$

For precision the exact integer numerators at the scales supplied in the two files are printed by the following commands. A weight-five support is a circuit, with four scalar multiples. Symmetrization adds both orientations and divides by two. The total number of five-circuits is therefore (V₁,₄+V₂,₃)/2 and the number split two versus three is V₂,₃/2. The bounds force at least 54 circuits in total and 43 of mixed type in every complementary-basis presentation. Each mixed circuit contains six pairs consisting of an input label and an output label. There are only 225 such pairs, while 43·6=258. At least two mixed circuits meet on both sides.

Run from here after the preceding dimension-fourteen replay:

```sh
python3 ../dimension14/verify_cross14.py n15-five.json ../dimension14/.replay/single.json five
python3 ../dimension14/verify_cross14.py n15-mixed.json ../dimension14/.replay/single.json mixed
```

## A restriction on the primal code

The evaluation code of any such counterexample must in fact have minimum distance at least **eight**. The argument uses the auxiliary theorem that a loopless list of rank t≤10 over F₅ admits a nonzero evaluation on every label whenever each sublist X has at most 2 rank(X)+1 labels. This holds in particular for two independent lists plus one extra form. Its proof uses flat reductions and eleven exact code-enumerator certificates. [One-extra-form theorem and replay](../small-covers/ten_cover.md)

A rank-five flat cannot contain eight labels. Its rank-three dependency code would give eight distinct projective points in PG(2,5) with no four collinear. They admit a partition into two sets of four with no three collinear. This allows compression into two directions, and a dense sublist in the quotient is excluded by the flat and minimum-distance bounds. Together with the rank-ten theorem this gives at least three units of slack in every proper flat of rank at least three. Three suitably chosen active labels of a weight-seven direction can now be made to agree. A nonzero sum test on the five remaining evaluations produces an admissible shift. [Proof of the flat and distance bounds](../small-covers/slack.md)

For the auxiliary enumeration `python3 ../small-covers/arc.py`, any admissible eight-point set contains a projective frame. Start with three noncollinear points. The union of the lines joining the three pairs contains at most six selected points, so a fourth lies on none of those lines. Projective coordinates identify the four with the standard frame. The checker examines all 17,550 completions of that frame and finds 6,690 satisfying the line bound. Every such completion has between four and nineteen admissible partitions.

## Limit of the counting argument

The [exact rational table](feasible_line15.json) still has zero full-support count after imposing primal distance eight, the profile and transposition identities, and the subset and projected-line occupancy tests. These quantities are rational averages. They cannot come from a matrix. For a genuine presentation let c and d count columns of each weight in the matrix and its inverse. The histogram mean is W[1,i]/4 at bin i. The pair profiles give its second moment matrix by adding both endpoint orders of each pair and then the mean on the diagonal. The covariance must be (c−d)(c−d)ᵀ/4, positive semidefinite of rank at most one. The dual statement uses the transposes. The stored table has strictly **negative** principal covariance determinants on bins (7,9) in W and (4,5) in V. Moreover each symmetrized nonzero shell count must be an even integer by free scalar multiplication, whereas W[1,7] is fractional. This diagnoses one table. The general exclusion uses a common representation of intersecting circuits, a quotient by actual differences of labels and complete cosets of the supported relation space, none of which the averaged identities enforce. Run from this directory:

```sh
python3 ../dimension14/check15.py feasible_line15.json
python3 check_local_caps.py feasible_line15.json
python3 moments.py
```

The second checker counts incidences by summing over coordinate subsets T of size b. A fixed support of size w lies in exactly binom(15−w,b−w) such subsets. For a column contained in T there are at most b−4 other contained columns by the proper-flat slack bound applied to the span of the coordinate axes in T. For a column outside T, adjoining its line modulo T gives rank b+1 and at most b−2 other columns in that span when b+1 is proper and at least three. Pair profiles count membership in this span by testing the four mixed directions and the opposite endpoint. The replay checks 354 inequalities over the rationals.

## Reduction to ranks eleven and twelve

An order-fifteen AJT failure implies a failure of the [one-extra-form theorem](../small-covers/ten_cover.md) in rank eleven or twelve. Here failure means a loopless spanning list with every sublist of size at most twice its rank plus one, on which no functional is everywhere nonzero.

Choose two of the five-circuits above sharing two labels. In the first circuit S, group these two together and put the other three in a second group. Rescale its five vectors so their unique relation has all coefficients one. Map their rank-four span onto a plane with independent axes u,v by sending the pair to u,−u and the triple to v,v,−2v. The relation is respected, so this defines a linear surjection. Quotient the whole ambient space by its two-dimensional kernel D. No other label lies in the span of S by the six-label rank-four exclusion. Thus the quotient is loopless. Keep one representative per group. A witness lifts, so the resulting list of 27 labels in rank 13 still fails.

For a proper quotient subspace with preimage F, passing to the quotient reduces twice the dimension by four. Its surplus (label count minus twice the dimension) is at most four minus the original slack of F, since merging only removes labels. If F has rank at least three its slack is at least three by the preceding flat bounds. If F=D it contains no labels. The whole quotient has surplus one. The second circuit gives a nonzero dependence with at most four terms after merging its shared pair. At least one label outside S retains its nonzero coefficient.

Suppose the one-extra-form theorem held also at ranks eleven and twelve. Then rank thirteen would be a first failing rank. The minimal-maximizer reduction in the linked proof applies to this very list: a proper surplus-one sublist would be solvable by induction and its two independent affine quotient lists by ordinary AJT through rank thirteen. Thus every proper sublist has surplus at most zero. The proper-flat and four-circuit reductions in that proof then force dependency distance at least five, contradicting the surviving dependence on at most four labels. Those reductions use only smaller ranks of the one-extra-form statement and ordinary AJT through the current rank. This establishes the implication.

**Localization inside the rank-thirteen quotient.** In fact every proper sublist of the 27-label quotient is two-arboric. Suppose a proper flat has surplus one. Its preimage F has original slack exactly three and no merger removes a label there, by the preceding bound. Write c for its codimension. The c-dimensional annihilator of F has evaluations supported on precisely the labels outside F, numbering 2c+3. The original evaluation code has minimum distance eight, so for c=1 the support has at least eight positions, and for c≥2 the Griesmer bound gives at least 8+2+(c−2)=c+8 positions. Hence c≥5. The quotient flat has rank 13−c≤8. Its labels satisfy the one-extra-form hypothesis and therefore admit a witness. Modulo this flat every outside sublist is two-arboric by adding the flat and applying the global surplus bound one. Extend the witness by affine gluing, using ordinary AJT in dimension c+1≤13 (the flat is nonempty and has positive rank). This would solve the full list. Thus no proper flat has positive surplus. A proper spanning sublist contains at most 26 labels, which proves the claim for all proper sublists.

Consequently deleting **any** label of this hypothetical quotient leaves two bases. Each such deletion has a witness by ordinary AJT, and every witness of the deletion vanishes on the omitted label. Equivalently the 27 corresponding hyperplanes would form an irredundant cover of the rank-thirteen dual space. This restriction holds before deciding the rank-eleven or rank-twelve cases.

**Multiplicity of private witnesses.** Every one of these hyperplanes contains at least 196,608 vectors that belong to no other covering hyperplane. Indeed, delete its label and choose one of the resulting two bases as coordinates. On the grid of nonzero coordinates the product P of the other thirteen basis forms has degree thirteen and is nonzero somewhere by AJT. Reduce P modulo the separate polynomials Xᵢ⁴−1. The remainder agrees on the grid, has total degree at most thirteen, and has individual degrees at most three.

For any lexicographic leading monomial with exponents eᵢ, a nonzero such remainder has at least ∏(4−eᵢ) nonzero grid values. To see this, view it as a polynomial in the first variable. Where its leading coefficient is nonzero it has at least 4−e₁ nonzero values. Induct on the remaining variables in the leading coefficient. With ∑eᵢ≤13 the minimum product occurs by concentrating the degree in as few variables as possible: transferring a unit from a smaller positive exponent to a larger one below three decreases the product. Four exponents three and one exponent one give 3·4⁸=196,608. Every counted vector must vanish on the omitted label. The 27 private sets are disjoint; in particular at least 5,308,416 evaluations have weight exactly 26, or 1,327,104 after identifying nonzero scalar multiples.
