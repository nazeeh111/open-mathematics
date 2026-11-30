# Zero-parity involution pairs in the class-ten cover

Every square-one pair in $\gamma_2(U')$ satisfies the fourth-power law, where $U'$ is the class-ten [finite cover of order $2^{268}$](finite-images.md). This concerns all actual square-one elements of the cover in that subgroup.

For square-one $x,y$ the fourth power of $xy$ is $[x,y]^2$. Put $W=\gamma_6(U')$, which the [verifier](class10_derived_probe.g) checks is elementary abelian. If both inputs are in $\gamma_3$, their commutator is in $W$ and its square is one. If one input starts in degree three and the other in degree two, their commutator starts in degree five. Changes to the higher coordinates change it by an element of $W$. Such an element is square-one and commutes with $\gamma_5$ since the class is ten. The square thus depends only on the first cubic and quadratic coordinates in this case.

When both inputs start in degree two, their commutator is in $\gamma_4$. Changing either input by $\gamma_5$ changes that commutator by a factor in $\gamma_7$, which is square-one and centralizes $\gamma_4$. It therefore suffices to check the two inputs through degree four.

## Prefixes that could lift to involutions

The verifier enumerates all 64 quadratic coordinate vectors, keeping any nonzero one whose square is trivial through degree four. For each it solves the affine equation requiring the square to vanish through degree five, with the eight cubic coordinates allowed to vary. Every surviving cubic choice is treated individually, so possible cubic cross terms in the final pair law are retained.

For each surviving prefix $a$, add an element $h$ in degree four and solve the equation that $(ah)^2$ vanish through degree six. This is affine in the 18 quartic coordinates. The new term modulo $\gamma_7$ is $[h,a]$ because $h^2$ belongs to $\gamma_8$. The resulting space contains every prefix through degree four of an actual square-one element. It may also contain prefixes that do not lift, which is permissible for a test that vanishes on the entire space. The verifier checks the relevant early square containments on pc generators. They hold on each whole layer since the commutator subgroup of $\gamma_i$ belongs to $\gamma_{2i}$.

This produces six nonzero quadratic types and 96 affine quartic families, each with eight direction vectors. For a purely cubic input, its degree-six square cannot change under a correction in $\gamma_4$. The verifier therefore retains each of the cubic choices whose square is trivial through degree six.

## Pair checks

Write $g=[x,y]\in\gamma_4$. For two quartic corrections $p,q\in\gamma_4$, the commutator $[xp,yq]$ equals $g[p,y][x,q]$ modulo $\gamma_7$. Indeed $[p,q]\in\gamma_8$ and the conjugation corrections are in $\gamma_7$ or higher. The two weight-six factors have square one. The effect of their product on the square of $g$ is its commutator with $g$, in the central group $\gamma_{10}$. It depends linearly on the two quartic vectors. Thus checking the base point and the separate direction vectors in each pair of affine families suffices.

The resulting 79,152 quadratic/quadratic basis checks and 78 cubic/quadratic checks all give zero defect. Together with the elementary sixth layer for two cubic inputs, this covers every square-one pair in $\gamma_2(U')$.

Run with the same GAP and ANUPQ installation as the upper-cover computation.

    gap -q -b -T -K 768m -c 'Read("class10_derived_probe.g"); ForceQuitGap(0);'
