# The elementary quotient has dimension 113

Let F=ℤ*C₃*C₅ map onto Q by the three generators x,a,d in the [power-row oracle](../README.md). Its kernel R is free on the 22,529 numbered chords. Define U=R/[R,R]R² and let W be U factored by the span of all u⁴ with u in F projecting to a bad element of Q. **Over F₂, dim W=113 and the relation span has dimension 22,416.** The calculation includes all choices of lift u. This is the elementary input to the nonsplit class-two computation. The target's membership in the higher power-relation group is a separate question.

## Which cycles are relations?

Use the full positive Cayley graph on x,a,d. Project binary edge chains into chord coordinates by the polygon replacements in the [free-basis construction](../README.md). A tree edge contributes zero, a chord contributes its unit coordinate, and the omitted edge of each a- or d-polygon contributes the sum of its remaining edges.

An element of Q with order one or two imposes no fourth-power relation on U because u² already belongs to R. Every element of order four in Q is bad since the additive matrix base has exponent two. For each cyclic subgroup H of order four, identify edges of the right Cayley graph under the left action of H. Transfer a quotient edge to the sum of its four lifts. The required subspace is the sum of the images of **all cycles** of these quotient graphs after passing to chord coordinates.

For the forward inclusion, if u maps to a generator of H, its based walk in the quotient graph is closed, and transfer gives the walk u⁴ in the full graph. Conversely a based quotient loop w maps to some element of H. If the image generates H, the transfer is a bad fourth power. If the image has order one or two, fix a based loop t whose image generates H. Both wt and t have images generating H, and w=(wt)t⁻¹. Thus the binary transfer of w is a sum of transfers already covered. Cycles are spanned by based loops. The entire relation subspace is invariant under the left Q action, since conjugation sends bad fourth powers to bad fourth powers.

## Computing an upper bound on the dimension

1. The [sampler](scan.py) constructs the four-sheeted quotient graph for each selected H. Its 3,840 vertices and 11,520 directed edges give 7,681 fundamental cycles before passing to chord coordinates. Sixty-four subgroups contribute a total of 35,200 nonzero transfer rows using seed 2049. Independent rows in this sample already span dimension 22,393. The quotient at this stage has dimension 136. [Seed record](seed.txt) · [Rank record](rank.txt)
2. The [packed elimination](reduce.cpp) works over F₂. In each panel of at most eight columns it selects independent pivot rows, clears the panel on those pivots, and uses their tabulated sums to clear the other rows. The free coordinates of the resulting row-reduced matrix give the images of all 22,529 original columns. The recorded rank and dimension use the complete scan of the sample.
3. The [closure calculation](close.py) finds 15 conjugacy classes of order-four cyclic subgroups, of size 120 each. Adding every cycle transfer from one representative of each class lowers the quotient dimension from 136 to 121.
4. To close under Q, write pᵢ for the image of the ith chord. Select one original chord as a lift of each current coordinate unit and extend this selection linearly to a section σ. For every i the vector eᵢ+σ(pᵢ) is already in the known relation space, so its left translate by any generator s of Q is a true relation. These vectors span the current kernel. The program projects their translates by summing the edge labels on the translated fundamental loops. They give eight more independent relations. Repeating the calculation in dimension 113 gives no further relations. [Closure record](closure.txt)

Every imposed row is justified by a bad fourth power, its linear span, or Q-invariance of that span. This proves dim W≤113. At termination the constructed kernel is Q-invariant and contains the transfers for every conjugacy class representative. Hence it contains all required transfers, proving the opposite inequality.

## Independent verification and explicit coordinates

The [direct verifier](verify_all.cpp) enumerates all 1,800 cyclic subgroups individually, using independently coded finite-field and affine multiplication. The [data adapter](verify_all.py) obtains the missing polygon-edge labels by summing the other edges around the same polygon. For each four-element orbit sum on a coset edge, the verifier propagates a vertex potential and checks its difference on **every** directed edge. The cochain is therefore a gradient, so all its cycle sums vanish. The supplied projection columns contain a full 113-element unit basis, proving that the resulting image actually has dimension 113. This independent lower bound uses neither sampled subgroup sufficiency nor a conjugacy-class assumption. [Recorded check](all-verified.txt)

[quotient.z](quotient.z) is a zlib-compressed binary file. After decompression its first two unsigned 32-bit little-endian words are 22529 and 113. Each following 15-byte little-endian integer is one original chord's coordinate vector. The least significant bit is coordinate zero. Projection of any closed word is the XOR of its signed chord images; in this elementary layer the signs drop out. For example x² has image `0x2000000004000000000000000` and x⁴ has image zero.

[module-data.json](module-data.json) contains a based word in x,a,d and inverses for each of the 113 coordinate units. The x, a and d matrices are stored as lists of 113 hexadecimal **column** images. They act by left translation of loops, corresponding to conjugation r↦srs⁻¹. [The exporter](module.py) checks each operator on all 22,529 original chords. The SHA-256 digests are `a9a2b584484ef89da3592205368ce726f7230f855be4f8d9ca585922c3fadd77` for the compressed projection and `65409667726cdab4341c39f1dd7ba88f7ada895b47f8ee90f477fa7206d1808d` for the JSON.

As an additional, smaller lower bound, let Y be the verified [82-dimensional group algebra quotient](../../../free-class-two/README.md) on which all bad four-term norm operators vanish. Lift x into Y³⋊Q using the identity algebra element in the first copy of Y. Lift a and d with the corresponding coboundaries (1+a) and (1+d) in the other two copies, preserving the polygon relations. All bad fourth powers vanish in this group. The cycle image has [dimension 101](lower.txt), as computed by [direct evaluation](lower.py).

## The free three-generator kernel has dimension 173

Removing the orders on the two chosen odd lifts gives a second exact dimension. Let E₀ be the free-product extension just computed; its elementary kernel is W. Let E₁ instead use a free group on x,a,d, retaining the same requirement that all bad fourth powers vanish and the kernel is elementary. This is the [earlier nonsplit elementary construction](../../README.md) in a Nielsen-equivalent free generating system: the old linear generators are d a⁻¹ and a.

For H of order three or five put e_H=Σₕ∈H h in the 82-dimensional algebra Y. This is an idempotent since |H| is odd. The left module Y e_H is universal for an H-fixed generator in a module annihilated by J. Indeed, sending the identity of Y to any such fixed element m gives a module map Y→M whose restriction sends e_H to m.

Set P=Y e_〈a〉 ⊕ Y e_〈d〉. There is an isomorphism E₁ ≅ P⋊E₀ with E₀ acting via Q. To see this, send the three free generators to the standard x in E₀, (e_〈a〉,a₀), and (e_〈d〉,d₀), where a₀ and d₀ have orders three and five. The last two lifts have cube and fifth power e_〈a〉 and e_〈d〉, respectively, so the images generate the semidirect product. Its kernel over Q is elementary since W acts trivially on P. Every bad fourth power vanishes since the norm acts as zero on P and the law holds in E₀.

Conversely, inside E₁ the lifts a,d have orders dividing six and ten. Sending a₀ to a⁴ and d₀ to d⁶, and keeping x, defines a homomorphism E₀→E₁ by the presentation and the bad-power laws. The kernel of E₁ is annihilated by J, by comparing the fourth powers of y and my for every bad lift y and kernel element m. The elements a³ and d⁵ are fixed by a and d, respectively. The two module homomorphisms e_〈a〉↦a³ and e_〈d〉↦d⁵ are equivariant, giving a reverse map from P⋊E₀. The compositions fix the displayed generators. Finally, right multiplication by the two norm sums on Y has respective ranks 34 and 26 by [exact binary elimination](lower.txt). The elementary kernel dimension for the free source is therefore 113+34+26=173.

## Replay

The checks use Python 3 and a C++20 compiler. The packed binary helpers expect a little-endian host. Run from this directory and place intermediate files in a project working directory. The sample matrix takes about 95 MiB; only the compressed final projection is stored in the repository.

```sh
mkdir -p .work
c++ -std=c++20 -O3 reduce.cpp -o .work/reduce
c++ -std=c++20 -O3 verify_all.cpp -o .work/check-all
python3 -B check_reducer.py .work/reduce .work
python3 -B scan.py .work/seed.bin
.work/reduce .work/seed.bin .work/projection.bin 600
python3 -B close.py .work/projection.bin --output .work/quotient.z
cmp quotient.z .work/quotient.z
python3 -B close.py quotient.z --verify
python3 -B verify_all.py .work/check-all | diff -u all-verified.txt -
python3 -B module.py | diff -u module-data.json -
python3 -B lower.py | diff -u lower.txt -
```

The packed scan ran to completion on arm64 with Python 3.14.7 and Apple Clang 21.0.0. Its last argument is a time limit in seconds. A scan hitting that limit reports a partial panel prefix on standard error; the recorded full sample has rank 22,393. The small reducer controls compare ten cases, including partial panels and dependent rows, against direct Gaussian elimination.
