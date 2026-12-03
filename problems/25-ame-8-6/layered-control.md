# Two independent four-party tensors and four pair gates

Group eight physical sites into four pairs. Start with two four-party states and apply a unitary at each corresponding pair of sites, with one input from each state. For the resulting tensor to be AME, the two starting tensors must both be AME(4,d): across two intact pairs versus the other two, the pair gates are local unitaries, and the marginal spectra are products. Conversely this hypothesis guarantees these three complementary cut pairs. Other cuts depend on the gates.

## An exact positive control

Take any odd finite field with at least four distinct nonzero square values, for instance the field of eleven elements. Choose $t_1,\ldots,t_4$ distinct up to sign and nonzero. For each parent use the normalized equal superposition of evaluations of a linear polynomial at the four points $t_j^2$. Pairwise interpolation proves both four-party parents are AME. At pair j use the computational-basis permutation
$$
 (a,b)\longmapsto(a+t_j b,\ a-t_j b).
$$
This is a unitary gate; its four-index tensor is itself perfect since every two of the four linear forms $a,b,a+t_jb,a-t_jb$ are independent. For independent input polynomials $f,g$ the outputs evaluate $p(X)=f(X^2)+Xg(X^2)$ at $t_j,-t_j$. These are all cubic polynomials at eight distinct points. Every four coordinates determine the polynomial, so every four-site reduction of the normalized tensor is exactly the identity divided by the fourth power of the field size. This construction verifies that the network connectivity alone permits an exact solution.

Replacing the field by arithmetic modulo six fails even locally, since the two output forms then have a noninvertible determinant. More generally, keeping both parents on minimal-support arrays and using only pairwise permutations leaves at most 1296 global words, ruled out in dimension six by the [support bound](support.md). Six-level four-party quantum tensors allow a larger support.
