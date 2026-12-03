# Restrictions on a least counterexample

Let E be the n-dimensional dual space of the input. Its 2n labelled forms are the coordinate basis and the output-row basis. A witness is a functional on E nonzero on every label. Any partition of the labels into two bases presents the same problem. Assume there is a counterexample of least dimension over its field.

## Two dense subspaces

For a proper subspace F of dimension r≥2 the number of labels it contains is at most 2r−2. It suffices to exclude 2r and 2r−1 since neither basis contributes more than r labels. Write k=n−r.

If F contains two whole bases of F, take a local witness there using AJT in dimension r. Extend this local functional to E. The outside labels now give two affine bases on the k-dimensional quotient: their linear parts form two bases. Homogenize with a common variable t and adjoin the form t to each color. In dimension k+1<n these two bases have a witness. Dividing by the nonzero t gives an affine witness extending the chosen values.

With 2r−1 labels, one local color is deficient by one. Its k+1 outside labels have a one-dimensional space of relations upon projection modulo F. A generator lifts to a nonzero h in F outside the span of the deficient local color, since the original color was independent. Complete the deficient color by h. A local witness f is nonzero on h and all local labels. Now extend t f to E in k+1 variables. The k+1 homogenized outside labels of the deficient color are independent, because their only relation among the quotient linear parts evaluates to t f(h). The other outside labels together with t form a basis. Lower-dimensional AJT again gives a witness. Both arguments are valid over every field covered by the conjecture.

## A uniform restriction that allows descent

In odd characteristic there cannot be 2r−2 labels of rank r≥3 such that every r of them are independent. This is the uniform matroid restriction U_{r,2r−2}. The assertion also applies when r=n.

The two colors meet the restriction either in r−1 labels each or in r and r−2, up to interchange. In the latter case take the larger side as input. Its r chosen forms span the restriction, so each of the r−2 chosen output rows has zero entries outside those r input positions. A symmetric exchange of input j and output i is allowed precisely when Aᵢⱼ(A⁻¹)ⱼᵢ is nonzero: these are the two basis replacement tests. If no chosen input can be exchanged with an unchosen output, summing (A⁻¹A)ⱼⱼ over the r inputs equals summing (AA⁻¹)ᵢᵢ over the r−2 outputs. This implies 2=0. Make a permitted exchange to obtain two groups of size r−1.

Their spans are distinct hyperplanes of the rank-r span and meet in a subspace D of dimension r−2. No chosen label belongs to D, since it would be in the span of the opposite r−1 labels. Each group becomes a single nonzero projective direction in E/D. In each color all outside labels remain independent of that direction and each other: after removing r−2 proportional copies one has exactly dim(E/D) spanning labels. A witness for the two quotient bases lifts to E and is nonzero on all the original labels.

## Consequence in the five-element field

In dimension fourteen the [lower-dimensional results](../dimension13/README.md) and [small-support descents](../split-enumerators.md) imply that all sets of up to four labels are independent in a counterexample. Six labels of rank four would therefore give U_{4,6}, which the preceding result excludes. In code language the dual graph code has second generalized Hamming weight at least seven: two independent relations on at most six positions would leave at most rank four, and a relation space of dimension two on five or fewer positions would already give a relation on at most four by cancelling a shared position.

In particular take any two columns of the dual presentation. Their graph words have input support on two axes. If the union of the two output supports had size at most four, their span would violate the six-position bound. This condition holds in both orientations used to symmetrize the dual enumerator. The [previous rational relaxation point](../dimension13/relaxation14.json) assigns positive mass to the dual profile with ten zero rows, no single-column rows, and four cancellation multiplicities equal to one. Its column union has size four, excluding that point.
