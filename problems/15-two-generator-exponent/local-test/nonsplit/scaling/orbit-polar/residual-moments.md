# An obstruction to summing conjugates of the five-plane certificate

The [10,463-term certificate](README.md#unrestricted-weights-on-the-five-common-image-planes) gives an identity after projecting the eighth-power test to five systems of orbit coordinates. Take its sum minus its target and let $r$ be the reduction of its **ungrouped linear edge coefficients** modulo two. No odd sum of conjugates of this certificate cancels $r$. More precisely, any sum with zero raw binary residual must use an even number of conjugators over **each** of the 60 elements of the linear complement.

An edge has a group coordinate $(A,h)$ and one of three types. Write $r_{h,j}(A)$ for its residual bit. For fixed $h,j$, the sum of these bits on each coset of each common-image plane is zero. Indeed each projected residual vanishes modulo four and its quadratic correction has an even coefficient. In particular its total mass is zero. Every linear functional on the eight packing bits of $A$ is a sum of functionals constant on cosets of the five planes: their annihilators span the dual because their intersection is zero. Hence the constant and linear moments of each fiber vanish.

For bit indices $i<k$ write the quadratic moment of a fiber as $\sum_A r_{h,j}(A) A_i A_k$ over $\mathbf F_2$. A translation adds a constant to each bit. The change of their product is affine linear in $A$, so translating any fiber preserves all its quadratic moments. Left multiplication by $(V,g)$ sends $(A,h)$ to $(V+gA,gh)$. Thus on residuals with vanishing constant and linear moments the quadratic moment vector of a conjugate depends only on $g$.

Two exact checks give different levels of information.

* On positive $x$-edges give $(A,h)$ the binary weight equal to the product of **bits 0 and 6 of $h^{-1}A$** in the repository's matrix encoding. Use zero on the spokes. The resulting evaluation of $r$ is one. Left multiplication by $(0,g)$ preserves $h^{-1}A$ exactly. The preceding translation argument applies in the $h^{-1}A$ coordinates too. This evaluation is therefore one on every conjugate of $r$.
* Retain all 28 quadratic moments of each of the 180 fibers. The 60 vectors from the distinct linear parts have binary rank **60**. A conjugate sum with zero raw residual has zero quadratic moment vector. Independence forces each of the 60 multiplicities to vanish modulo two.

The [binary checker](residual_moments.py) reconstructs $r$ from signed seed-word paths and the published coefficients, then verifies the two statements. Run `python3 -B residual_moments.py` from this directory. Neither conclusion constrains sums formed from different certificates unless their residuals are also evaluated.

## Information lost by the plane projections

The following dimensions describe *a single binary edge fiber*, independently of the chosen certificate. Start with functions on the 256 matrices whose coset sums vanish for the indicated planes. Successively impose the vanishing of every moment of degree $d$, using products of $d$ distinct packing bits. The table gives the dimension removed at each degree.

| Planes | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Five common-image planes | 0 | 0 | 6 | 36 | 65 | 56 | 28 | 8 | 1 |
| Both common-image and common-kernel planes | 0 | 0 | 2 | 24 | 61 | 56 | 28 | 8 | 1 |

To reproduce the counts, represent a coset indicator by a 256-bit row and perform binary elimination. Then append the evaluation rows of the squarefree monomials in increasing degree. These monomials span all functions on eight bits, so the dimension after degree eight is zero. For the five common-image planes, quadratic moments recover six further binary coordinates per fiber. The 60-column check above uses all 28 monomials per fiber and does not require a choice of six.
