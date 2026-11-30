# Pairs in the derived subgroup of the class-nine cover

Let $Q=U'/\gamma_{10}(U')$ as in the [class-nine gap calculation](class9_gap.md). Every square-one pair with both inputs in $\gamma_2(Q)$ satisfies the fourth-power law. This also holds in any quotient by a subgroup of $\gamma_9(Q)$, even for its newly created square-one elements.

For square-one $x,y\in\gamma_2$, the fourth power of their product is $[x,y]^2$. Changing either input by an element of $\gamma_4$ changes its weight-four commutator by a factor in $\gamma_6$. That factor has square one and commutes with the weight-four term in class nine, so the square is unchanged. Thus the potential defect depends only on the two inputs modulo $\gamma_4$.

There are six degree-two coordinates. Fix a choice and a representative $a$. Any square-one element lifting it must have trivial square through degree four, which is independent of the cubic coordinates. Vary the eight cubic coordinates next. The square through degree five is an affine function of those coordinates, because the square of a cubic correction begins in degree six. The verifier solves this linear equation over $\mathbb F_2$ for each of the 64 quadratic choices.

For a pair of surviving quadratic choices, the potential defect is jointly affine in the two sets of cubic coordinates. A single cubic variation changes the commutator by its weight-five bracket with the other quadratic input, modulo weight six. Two cubic variations contribute only in weight six. In the square of the commutator the weight-five change contributes its bracket with the original weight-four component, in degree nine. Its own square starts in weight ten. Hence testing the origin of each pair of affine families and each single direction tests the entire pair of spaces.

The [GAP verifier](class9_weight2_probe.g) finds seven affine families with direction ranks $8,4,4,4,4,4,4$. Across 28 unordered family pairs, all 284 affine basis evaluations have zero defect in $Q$. Thus higher square-lift constraints are unnecessary for this family. The weight-five square constraints used here are preserved by all central quotients over the exact class-eight quotient, which is why the test also covers involutions acquired in those quotients.

Combined with the [weight-three test](class9_gap.md#any-input-in-the-third-lower-central-subgroup), any remaining pair defect in a rank-one extension must involve at least one input with nonzero marked parity. These calculations leave the remaining pair families open.
