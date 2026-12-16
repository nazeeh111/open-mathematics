# Signs of reversal changes in regular tournaments

Every single-edge reversal in a regular tournament removes a net one triangle. The [new paper](dense-cuts.pdf) proves the analogous statement for the total and every upper tail at sufficiently large orders. Its proof leaves the all-orders statement open. Exact searches for a nondecreasing edge gave decreases throughout the tested regular examples, including every edge of the clockwise tournaments on 25, 35 and 47 vertices. Longer cycles can change in the opposite direction. On 13 vertices there is already a regular example with positive *mean* change at length six.

For a different unbounded family, a [paired regular extension](paired-extension.md) has a specified edge that decreases every length, independently of the orientations at its new base index.

## Exact mean changes at lengths four and five

Let T be regular of odd order n≥3 and degree d=(n−1)/2. Let Dₗ be the sum over the arcs of their individual reversal changes in the number of cycles of length l. Set K=A−Aᵀ, where A is the zero-one adjacency matrix with zero diagonal. For each four-set consider the signs of the three products of K-entries around its undirected Hamilton cycles. Reversing the traversal preserves the product. Let N count four-sets where all three products are negative. Then

* D₄ = 3n(n−1)/8 − tr(K⁴)/8 ≤ −n(n−1)(n−3)/8.
* D₅ = −binom(n,4) − 8N.

In particular both means are strictly negative when n≥5. The length-four changes of individual arcs can be positive. For example, the order-13 rows in the [search transcript](regular-sign.txt) give a change of +4 on reversing 12 → 3.

**Walk comparison.** The change for an arc u → v at length l counts simple paths of length l−1 from u to v minus those from v to u. For unrestricted walks the corresponding sum over arcs is −tr(KA^(l−1)). Regularity makes the constant vector a left and right eigenvector of A with eigenvalue d. On its orthogonal complement A=(K−I)/2, with eigenvalues −1/2+iμ where i denotes the imaginary unit and the μ are real. On this complement K has eigenvalues 2iμ. Thus the unrestricted sum is the sum of 2μ Im((−1/2+iμ)^(l−1)). We have Σμ²=n(n−1)/4 by the squared Frobenius norm of K, and 16Σμ⁴=tr(K⁴).

Between distinct endpoints all walks of length three are simple. Expanding the cubic gives 3Σμ²/2−2Σμ⁴. Cauchy's inequality on the n−1 numbers μ² gives the asserted upper bound for D₄.

For walks of length four, the unrestricted sum is 4Σμ⁴−Σμ². A nonsimple walk between distinct endpoints repeats the first vertex at position three or the last vertex at position one, with positions starting at zero. Either event requires the edge from the path start to its end. Every vertex belongs to t=d(d+1)/2 cyclic triangles: its d out-neighbors send d² arcs in total, of which binom(d,2) stay inside that set, and all remaining ones end at in-neighbors of the vertex. For each oriented arc e, either repeat has t possibilities, and their intersection counts the triangles through e. Summing over arcs subtracts 2ndt−nt from the unrestricted difference. Hence

$$D_5=\operatorname{tr}(K^4)/4-n(n-1)/4-nt(2d-1).$$

The trace sums signed closed walks on four positions. Walks using at most three distinct vertices contribute n(n−1)(2n−3), since traversing a pair of opposite edges contributes a factor −1 and there are two such pairs. The three cyclic products on four distinct vertices multiply to −1 by skew symmetry, as is checked by ordering those vertices and writing the three Hamilton cycles. Their sum is 1 or −3. Each product occurs eight times in the trace. Consequently tr(K⁴)=n(n−1)(2n−3)+8 binom(n,4)−32N. Substitution gives the length-five identity.

## Opposite mean signs at greater lengths

For fixed even l≥4 along any sequence of regular tournaments with operator norm ‖K‖≥εn for a fixed ε>0, the sign of Dₗ is eventually (−1)^((l−2)/2). Indeed, in the walk sum the highest-order term is 2(−1)^((l−2)/2) Σμˡ. At least one |μ| is at least εn/2, and all μˡ are nonnegative. Lower terms in the expansion have degree at most l−2 in μ, hence their total is Oₗ(n^(l−1)). Imposing distinctness changes the sum by at most binom(l,2)n^(l−1), since any particular position equality leaves at most l−1 free labels. This proves the asymptotic claim. The comparison is at fixed length.

In the clockwise tournament on n=2d+1 residues, each vertex beats its next d successors. The Fourier character at frequency one gives an adjacency eigenvalue with imaginary part cot(π/(2n))/2 by the finite geometric sum, so the norm hypothesis holds. These tournaments also attain D₅=−binom(n,4). Under relabeling j↦2j modulo n, the arc on labels s<t points forward exactly when s and t have the same parity. This amounts to changing signs at odd vertices in the skew matrix of the transitive tournament. All four-cycle products are invariant under those sign changes, and the transitive matrix has N=0.

At length six the exact result for this family is

$$D_6=-49{d\choose3}+16{d\choose4}+256{d\choose5}+192{d\choose6}.$$

It equals +988 at n=13. In the binomial basis with variable d−6 the coefficients are 988,4577,7946,7727,4432,1408,192, so all subsequent odd orders give positive sums. For the [coefficient calculation](regular-sign-lengths.py), fix the parity sequence q of the sorted l selected labels. Write them as 2yⱼ+qⱼ. The y's are nondecreasing, with a strict rise whenever qⱼ≥qⱼ₊₁, and the last y is at most d−qₗ. Thus the number of choices is binom(d+l−qₗ−r,l), where r counts strict rises required. For those labels enumerate directed Hamilton paths. Each has a closing or nonclosing endpoint orientation. Summing reversal changes counts a nonclosing path with +1 and a closing path with −1, rooted at its endpoints. Each weight is a polynomial of degree at most l in d and the argument of the binomial is nonnegative for d≥0. Evaluations at 0 through l therefore determine its coefficients exactly. [Computed coefficients](regular-sign-lengths.txt)

## Exact all-length searches

The [annealing search](regular-sign.cpp) fixes the oriented pair 0 → 1, maximizes its relative change and uses only cyclic triangle reversals preserving every vertex degree. It samples prime tournaments in which every arc has a two-edge shortcut. A subset recurrence computes both directional path counts with the same allowed interior sets. The [audit](regular-sign-audit.cpp) verifies regularity, primality and the shortcut condition and independently counts paths from each individual start. All arcs of the four reported tournaments have strictly negative total change. [Search outcomes](regular-sign.txt) · [Full-graph checks](regular-sign-audit.txt)

For the clockwise family the [path-forest recurrence](regular-sign-carousel.cpp) handles larger orders. Use the parity relabeling above and insert the vertices in increasing order. At each stage keep an unordered collection of disjoint directed paths, classified by the first and last vertex parity of each component. A reserved first endpoint and a reserved last endpoint have a third, locked label, which prevents attachment there. Each new vertex can be unused unless prescribed, form a singleton, extend one component, or join two distinct components, one preceding it and one following it. A preceding endpoint must have the new parity and a following endpoint must have opposite parity, by the explicit arc rule. At a prescribed start disallow predecessors and at a prescribed end disallow successors. When selecting two components in the same class subtract one from the second multiplicity. Deleting the new vertex recovers the previous collection and both of its attachment choices. A component carrying both locked endpoints contributes only if it is the sole component; then all later vertices are unused. Discard any state with more components than the remaining vertices plus one. Four 64-bit limbs with overflow checks suffice: all forests through order 47 are bounded by e·47!·2⁴⁷ by concatenating paths in a canonical order and recording cuts. Translation leaves only d endpoint pairs to examine. The [58 counts](regular-sign-carousel.txt) at orders 13, 25, 35 and 47 give strict descent for every arc of each tournament. Order 13 was also checked by simple-path enumeration.

Finally consider a quotient Q in which vertex i is replaced by a clockwise regular module of odd size wᵢ. The expanded tournament is regular precisely if its skew adjacency matrix at the quotient level satisfies K_Q w=0. This follows by adding the internal outdegree (wᵢ−1)/2 to the sizes of its out-neighbor blocks. For odd quotient orders through seven the [enumerator](regular-sign-bases.cpp) generates each tournament type using the repository canonicalization. The vector of alternating Pfaffian minors of a skew matrix lies in its kernel, by expanding the Pfaffian after duplicating one row and column. Each maximal minor Pfaffian here is odd since the number of perfect matchings on an even number of vertices is odd and each term is ±1. Thus the kernel is one-dimensional, and normalizing by the common divisor gives its primitive integral vector. The checker also multiplies each retained vector by K_Q directly. Fifteen types of orders three, five or seven have positive primitive weights. Their [weights and quotient rows](regular-sign-bases.txt) define substitutions of orders up to 35.

The [cross-edge calculation](regular-sign-blowup.py) enumerates directed words on quotient vertices by multiplicity vector and last block, with a fixed initial block. Consecutive appearances of the same block were compressed into one run. For each block with r appearances, its expansion weight is the number of ordered r-tuples of disjoint nonempty paths, as in the module calculation. Multiply these weights to count all simple paths with the selected boundary blocks. Their endpoints are equivalent under independent cyclic translations inside the blocks, so dividing by the product of block sizes gives the count at each endpoint pair. Every cross-edge decreased the total at the tested primitive weights. [Cross-edge results](regular-sign-blowup.txt)

## Reproduction

Run from this directory with a C++17 compiler and Python 3.

```sh
c++ -std=c++17 -O3 regular-sign.cpp -o regular-sign.local
./regular-sign.local 13 8 550
./regular-sign.local 15 6 350
./regular-sign.local 17 3 130
./regular-sign.local 19 3 30
c++ -std=c++17 -O3 regular-sign-audit.cpp -o regular-sign-audit.local
./regular-sign-audit.local < regular-sign.txt | diff - regular-sign-audit.txt
python3 regular-sign-lengths.py | diff - regular-sign-lengths.txt
c++ -std=c++17 -O3 regular-sign-carousel.cpp -o regular-sign-carousel.local
for n in 13 25 35 47; do ./regular-sign-carousel.local "$n"; done | diff - regular-sign-carousel.txt
c++ -std=c++17 -O3 regular-sign-bases.cpp -o regular-sign-bases.local
./regular-sign-bases.local | diff - regular-sign-bases.txt
python3 regular-sign-blowup.py | diff - regular-sign-blowup.txt
```
