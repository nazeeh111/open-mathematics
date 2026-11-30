# Class-ten mixed pairs with a high-weight input

Let $U'$ be the [refined class-ten cover](finite-images.md). Every square-one pair with one input of nonzero marked parity and one input in $\gamma_3(U')$ satisfies the fourth-power law.

By the [single-mark prefix normalization](mark-prefix-normalization.md), the nonzero-parity input can be brought to its mark $m$ modulo $\gamma_5$. Apply the same automorphism to the other input $x$, preserving its lower-central weight. The potential defect is $[x,y]^2$. Replacing $y$ by $m$ changes the commutator in weight at least eight, so its square is unchanged in class ten for $x$ of weight at least three. If $x\in\gamma_5$, then $[x,m]\in\gamma_6$, which is elementary abelian. It remains to check weights three and four.

## Weight three

The square test $[x,m]^2$ depends on $x$ through weight five: a change of weight six alters this commutator in weight seven or higher and leaves its square unchanged. Enumerate the eight cubic coordinates. At fixed cubic representative $a$, the square through weight seven gives an affine equation in the 18 weight-four coordinates. Their squares start in weight eight. The verifier finds 12 nonzero feasible cubic choices, each with six free weight-four coordinates, and enumerates all 768 such prefixes.

For each weight-three/four prefix the square through weight eight is affine in the 24 weight-five coordinates. Their squares start in weight ten. All 768 prefixes are feasible, each with a ten-dimensional space of corrections. At fixed prefix and mark, varying the weight-five correction changes the commutator in weight six. Its own square is trivial, and its bracket with the original weight-four component lies in weight ten. Consequently $[x,m]^2$ is affine in these directions. The [GAP verifier](class10_mixed_probe.g) checks 33,792 origins and individual directions, all zero. Higher square constraints are unnecessary.

## Weight four

Here the defect depends only on the weight-four component of $x$. An input change in $\gamma_5$ changes the commutator in $\gamma_6$, whose square is trivial and whose bracket with the weight-five component starts in weight eleven. For the 18 weight-four coordinates both the weight-eight square of $x$ and the weight-ten square of $[x,m]$ are quadratic functions over $\mathbb F_2$. In each case the square on a product of representatives is the sum of their squares and the pairwise commutator terms, since those commutator terms are central in the relevant truncation.

GAP exports the five quadratic functions on single and double coordinate supports. The [enumerator](class10_mixed_weight4.py) evaluates them at all $2^{18}$ vectors. Of these, 4,147 pass the necessary square-through-eight condition. All four marked defects vanish on every one.

Run `Read("class10_mixed_probe.g");` with the GAP and ANUPQ setup of the finite-image calculation, and capture the output to a text file. Pass that file to `python3 class10_mixed_weight4.py` for the weight-four enumeration. The tests above leave the mixed case where the zero-parity input has weight exactly two to a separate calculation.
