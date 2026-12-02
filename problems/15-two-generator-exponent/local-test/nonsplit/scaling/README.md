# Sparse power rows for the nonsplit class-two construction

The later [global separating certificate](fixed-parity/README.md) proves that the distinguished target survives the full bad-power relation span. The calculations below record the intermediate reduction.

The [oracle](oracle.py) maps any signed word with fourth power trivial in the affine quotient to its exact normalized eighth-power row. It represents 253,789,185 possible scalar coordinates by lists of nonzero entries. It performs no global elimination.

Let Q=Mat₂(F₄)⋊SL₂(4). Map F=〈x〉*〈a | a³=1〉*〈d | d⁵=1〉 onto Q with x the identity-matrix translation and a,d in the linear complement. In the [existing field encoding](../../sylow.py) these images are (65,65), (0,45) and (0,47). Here 45 is the specified order-three generator and 47 is the product of the upper transvection with that generator. The graph construction checks that their images generate all 15,360 elements. Write R for the kernel. In an extension by a 2-group, order-three and order-five representatives can be chosen over their cyclic images. The map from F imposes these two torsion relations without needing a simultaneous section on the whole linear complement.

### A free basis for R

Number the vertices by positive breadth-first enumeration from the identity with generator order x,a,d. Each positive directed edge is distinct, including the two successive x-edges around an x-orbit of size two. The latter records the free infinite cyclic factor upstairs.

The full graph has 46,080 positive edges. For each a-orbit and d-orbit, list the positive cycle from its least vertex and delete the last edge of the cycle. When traversing a deleted edge, use the other edges of that cycle in reverse order and with opposite sign. The reverse traversal uses the inverse replacement path. These replacements account for exactly a³=1 and d⁵=1: the covering presentation complex for R attaches the positive monochromatic cycles, and imposing one boundary per orbit already imposes all its cyclic permutations. Removing one edge from each such boundary leaves an ordinary graph with the same fundamental group. There are 5,120 triangular and 3,072 pentagonal orbits. Build an undirected spanning tree in the remaining graph by breadth-first search, trying x,a,d,X,A,D in that order. The 15,359 tree edges collapse. Index the other **22,529** edges from one, by increasing (initial vertex, positive generator). The corresponding closed walks, based by the tree, freely generate R.

### The integral and scaled rows

For input word y, traverse y⁴ from the identity, replace deleted edges, erase tree edges and retain signed chord letters. Use commutator convention [u,v]=u⁻¹v⁻¹uv, and increasing generator order followed by [uⱼ,uᵢ] with i<j. Let Aᵢ be the signed count of letter i, and Cᵢⱼ the signed inversion count (j before i). These are the integral normal coordinates of y⁴ in the free class-two group on the chords. The product law has cross term Γ(A,B)ᵢⱼ=AⱼBᵢ.

At kernel exponent 2ᵇ with b≥3 the linear and commutator coordinates are reduced modulo 2ᵇ and 2ᵇ⁻¹, respectively. Put s=2ᵇ⁻². Raising y⁴ to the s-th power gives integral coordinates (sA, sC+binom(s,2)Γ(A,A)). Divide the coordinates by s and s/2, respectively, in their corresponding cyclic groups. The resulting normalized row over ℤ/4 is
```
(A, 2C+(s−1)Γ(A,A)).
```
The oracle emits b=3, so the coefficient of Γ is +1. For b≥4 it is −1 modulo four, obtained by negating the emitted central entries while keeping the linear entries. This is the scaling of the kernel word; computing one row does not decide its membership in the normal relation subgroup.

The target word x has y⁴ represented by the first chord twice. Its normalized target for x⁸ is 2 in the first linear coordinate. It is nonzero **before** imposing the bad-power rows. The bad word xaad maps to (65,113) and has signed chord list [649,1033,19,20], yielding linear and central coordinates. Kernel words, translated words and conjugates can all be given explicitly as signed input words. The class check labels an invertible pure translation as good and other quotient elements of order dividing four as bad.

### Run and verify

Run from this directory with Python 3. Lowercase letters are positive generators; uppercase letters are inverses. The empty word is permitted. A `word` request returns the image, class, signed chord list, integral normal form, and normalized sparse row. A `chord` request returns the signed free-product word for the based fundamental loop. Invalid letters and images whose order does not divide four are rejected.

```sh
python3 -B oracle.py <<'END'
{"word":"x"}
{"word":"xaad"}
{"word":"aaa"}
{"word":"ddddd"}
{"chord":-19}
END
python3 -B verify.py | diff -u verified.txt -
```

The [verifier](verify.py) reconstructs signed words in the original free product from the output chords, checks all positive cyclic relators at every vertex, and compares the normalized rows with a separate pair-position count on the full walks y⁸ and y¹⁶. It also checks inverse rows and the sign change between exponents eight and sixteen. The hundred-word sample and its seed are fixed. [Recorded results](verified.txt)

The [even-relation theorem](../../../nonsplit-even-relations.md) gives a verified 941-dimensional residual projection and identifies the remaining cross-subgroup dependencies.
