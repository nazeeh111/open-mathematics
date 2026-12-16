# The 80-point action on line residues

Let $V$ be the two-dimensional column space over 𝔽₄. For each of its five lines $L$, the action has sixteen points consisting of two column residues modulo $L$. A quotient element $(a,h)$ acts by replacing the line with $hL$, applying $h$ to both columns and adding the two columns of $a$. Take the free class-two exponent-eight kernel on these points and impose eighth power one on all bad lifts. A quotient 2-element is bad if it is outside the invertible translations.

**Every lift of an invertible translation has eighth power one in both line-spread actions below, including their graph-cocycle variants.** The calculations start with expressions for the target on two distinct origin points and extend them to all kernel words. The regular action has a larger kernel, and its membership problem remains open.

## Two distinct origin points

Let $z=(I,I)$ be translation by the identity matrix. Use the two coordinate lines and take the product of the origin generators on those two fibers. The 12-point prime-subfield orbit consists of the three lines defined over 𝔽₂ and two residues modulo each line for each of the two columns. The 96-element affine subgroup over 𝔽₂ preserves these points.

The [27-term certificate](local.json) expresses the scaled target as a sum of bad-power rows and their conjugation increments over ℤ/4. Each entry stores the coefficient, a row tag, the encoded translation and complement matrix, and two local point labels. The matrix encoding and row tags agree with the [affine point calculation](../affine256/README.md). Local points are ordered by the least nonzero encoded vector in the line, then by the two residues, using their least representatives in column order.

The [separate replay (by the author)](verify.py) rebuilds the full line action by testing collinearity with determinants. It checks the embedding of all 12 points under every element of the 96-element subgroup. It then collects the signed words directly in the full action and verifies that their sum equals the target.

## All inputs

A word supported on one line fiber has the same eighth power over $z$ as it does over a suitable bad translation. In fact, replace each column of the identity matrix by its representative in any complementary line. The resulting translation is singular and agrees with $z$ on that fiber, including on every point visited by its powers.

For two distinct lines, a matrix $s$ of determinant one can carry their ordered pair to the two coordinate lines. Applying $s$ on the left and $s^{-1}$ on the right of the residue columns induces an automorphism of the action and fixes $z$. Next translate both points to their respective origins. For each column, the map from $V$ to the direct sum of its quotients by the two distinct lines is an isomorphism, so one translation can specify both residues independently. Translations commute with $z$. The verified origin expression therefore applies to any ordered pair of distinct point generators.

For fixed $z$, write a kernel word in ordered powers of the point generators followed by powers of central commutators. In the scaled coordinates its eighth power over $z$ is a quadratic polynomial in the generator exponents. Singleton words with arbitrary exponents kill the single-variable terms, and the words given by two generators with exponent one kill the mixed terms. The central part contributes zero because the fourth power over $z$ visits each of the two positions of a central element twice, and squaring makes each coefficient a multiple of four in the commutator coordinates. This proves the claim for every kernel word over $z$. Right multiplication on the columns by an invertible matrix carries the conclusion from $I$ to every invertible shift. [Scaled power formula](../../../split-power-scaling.md)

## Twisted line spread

At the first coordinate line replace the translation stabilizer by

$$
D=\left\{\begin{pmatrix}a&c^2\\c&0\end{pmatrix}:a,c\in\mathbf F_4\right\}.
$$

The upper triangular subgroup $H$ of $\mathrm{SL}_2(\mathbf F_4)$ preserves $D$ by left multiplication. The action on $Q/(D\rtimes H)$ has 80 points. Over the line $L=s\langle e_1\rangle$, the fiber is the set of translation cosets modulo $D_L=sD$. Left multiplication by $\mathrm{SL}_2(\mathbf F_4)$ permutes the $D_L$. The two coordinate-line subspaces meet trivially, as one checks from the displayed matrix and its row swap. The action on pairs of lines then shows that all distinct $D_L$ are complementary as binary subspaces. This lets a single translation specify the two residues on any distinct fibers.

Every coset modulo $D$ contains a singular matrix. If the bottom-right entry is nonzero, vary the upper-left entry until the determinant vanishes. If the bottom-right entry is zero, cancel the bottom-left entry by the choice of $c$. Left multiplication gives the same property for every $D_L$. Thus any invertible translation acts on one fiber in the same way as some singular translation. This proves the good-power identity on words supported on a single fiber.

To treat two fibers, normalize the invertible translation by determinant-one left multiplication. Use $A=I$ for determinant one and $A=\operatorname{diag}(\omega,1)$ for determinant $\omega$, where $\omega^2+\omega+1=0$. Entrywise Frobenius preserves the spread and interchanges determinants $\omega$ and $\omega^2$.

Every determinant-one lower triangular matrix preserves $D$ by right multiplication, since its diagonal has the form $(r,r^2)$. For either of the two diagonal matrices $A$, simultaneous left multiplication by a lower triangular $s$ of determinant one and right multiplication by $A^{-1}s^{-1}A$ fixes $A$. The left action fixes $\langle e_2\rangle$. On the other four lines, parametrized by slope in 𝔽₄, the lower triangular matrices induce all affine transformations with nonzero slope multiplier. There are two unordered distinct-line classes, according to whether a line is $\langle e_2\rangle$. Reordering the two generators changes their product by a central commutator and therefore preserves its eighth power over the order-two translation. After translating the two points to origins, the two classes reduce to the pairs $\langle e_1\rangle,\langle e_2\rangle$ and $\langle e_1\rangle,\langle e_1+e_2\rangle$.

| Translation | First origin pair | Second origin pair |
| --- | ---: | ---: |
| $I$ | 13 terms | 43 terms |
| $\operatorname{diag}(\omega,1)$ | 1,962 terms | 1,983 terms |

The [determinant-one expressions](twisted-local.json) use the 12 local points, ordered by line and then by least encoded translation in the local coset. The [determinant-$\omega$ expressions](twisted-det2.json) use the full 80 points with the same ordering convention. Both are dictionaries keyed by the second line index, with zero-based line indices. The independent replay checks all four expressions in the full action. These pair relations and the single-fiber relations imply the result for arbitrary kernel words by the same quadratic argument.

## Graph-cocycle variants

Let $W$ be the translation space modulo the stabilizer at the first coordinate line. For the ordinary spread this stabilizer consists of matrices with zero bottom row. For the twisted spread it is the displayed subspace $D$. Instead of the split stabilizer, take the inverse image in the affine group of the graph of an $H$-cocycle in $W\rtimes H$. Write an upper triangular complement element as

$$
h=\begin{pmatrix}r&b\\0&r^{-1}\end{pmatrix},
\qquad t=br.
$$

Representatives of the nonzero cocycle classes use translation lifts $tE_{21}$ in the ordinary spread and $t^2E_{12}$ in the twisted spread, where $E_{ij}$ is the matrix unit. Both vanish on the diagonal subgroup of order three. Every cocycle can be made zero on this subgroup by translating its graph, since three is invertible on the binary quotient $W$. The [graph verifier](verify_cocycle.py) enumerates the possible values on the upper unipotent with upper-right entry one and checks the cocycle equations. Together that unipotent and the diagonal subgroup generate $H$. In the ordinary case the normalized values range over all sixteen bottom rows. Right multiplication by an invertible matrix is transitive on the nonzero rows. In the twisted case the normalized values are the four multiples of $E_{12}$. Right multiplication by the determinant-one lower triangular matrices is transitive on the three nonzero values. Thus the two explicit nonzero representatives suffice for these spreads.

The translation subgroup still acts by the same fiber quotients. Single-fiber matching by a singular translation and the simultaneous translation of two points to origins therefore work as before. For the ordinary graph, the right matrices with first row $(1,0)$ preserve the cocycle and realize every nonzero determinant. Right multiplication followed by determinant-one left multiplication normalizes each invertible translation to $I$. For the twisted graph we use $I$ and $\operatorname{diag}(\omega,1)$, and use Frobenius to carry the second case to determinant $\omega^2$.

For these normalized shifts, the simultaneous lower unipotents acting on the left and the corresponding right matrices fix the shift and preserve the graph. On lines they fix $\langle e_2\rangle$ and translate the four finite slopes. An unordered pair either contains $\langle e_2\rangle$ or is classified by the nonzero difference of its finite slopes. Frobenius interchanges the slope differences $\omega,\omega^2$ while fixing $I$, so there are three representative pairs for $I$ and four for $\operatorname{diag}(\omega,1)$.

| Graph-cocycle action | Shift | Verified expression sizes |
| --- | --- | --- |
| Ordinary spread | $I$ | 29, 13, 1,973 |
| Twisted spread | $I$ | 13, 42, 2,011 |
| Twisted spread | $\operatorname{diag}(\omega,1)$ | 2,034, 2,026, 1,957, 1,989 |

The [ordinary graph expressions](cocycle.json) and [twisted graph expressions](twisted-cocycle.json) use full-action point labels. The first two expressions over $I$ in each graph use only the 12 local points and the prime-subfield affine subgroup. Dictionary keys give the encoded shift and the zero-based index of the second origin line, with first origin line always zero. Lines are ordered by the least nonzero encoded vector and points in a fiber by least encoded translation, using the least determinant-one matrix with the line representative as first column. The verifier constructs left cosets directly and verifies all expressions by signed-word collection. The earlier quadratic argument then applies to every lift over an invertible translation in either graph variant.

## Replay

Run from this directory.

```sh
python3 -B verify.py
python3 -B verify_cocycle.py
python3 -B search.py local.json
python3 -B twisted.py
python3 -B cocycle.py
```

The search uses 3,300 local input rows before finding the expression. The certificate SHA-256 is `47460b0e4fc19aa76fc926ea73f6af7fcbd8ef5175f31c5d27f178f68d33a56d`.
