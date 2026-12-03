# Lifting five binary rank-47 schemes

**Partial result.** No rational scheme of at most 47 products can have 42 summands that are integral at two and reduce to 43 distinct summands of any one of AT47, KM47, C3, C4 or C5. The other five rational summands may have arbitrary denominators. The proof combines the specialization test below with the [modulo-four rank constraints](pole-test.md) on the exceptional residuals. The unrestricted rational rank remains open.

Here a summand is the rank-one tensor, so moving a scalar between its three factors leaves the matching test invariant. The schemes and their coordinate order come from Table 6 of [Tejasvi Singh Tomar, *Local optimality of rank-47 schemes for 4×4 matrix multiplication over F₂*, v2](https://hexagonmath.org/pdf/2611.00375v2#page=22). The [packed data](binary.txt) list three 16-bit hexadecimal masks per scheme per term, in the table's order. Bit $4i+j$ represents matrix entry $(i,j)$. The output factors use trace convention. [Kauers and Moosbauer](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers22i.pdf) previously reported modulo-four failures across a large binary collection.

## The obstruction at four

Write $T$ for the tensor of $\mathrm{tr}(ABC)$, and lift each binary factor $a_s,b_s,c_s$ initially by its zero-one representative. All 4,096 tensor coefficients have the required parity for each scheme. Writing arbitrary corrections as $a_s+2u_s,b_s+2v_s,c_s+2w_s$, the condition modulo four becomes a binary linear system. Its target is $(T-\sum_s a_s\otimes b_s\otimes c_s)/2$ modulo two. The linear terms are
$$
\sum_s (u_s\otimes b_s\otimes c_s+a_s\otimes v_s\otimes c_s+a_s\otimes b_s\otimes w_s).
$$
All 2,256 correction bits are free, including positions that initially vanish. For each scheme a [list of equations](certificates.json) sums to zero on every variable and to one on the right. The respective lists contain 523, 292, 598, 608 and 261 equations. Indices start at zero and encode $(i,j,k)$ as $256i+16j+k$ for flattened matrix entries.

A rank-one tensor with entries in the local ring $R=\mathbb Z_{(2)}$ and nonzero reduction has a factorization over $R$: scale two factors to be primitive, then absorb the scalar into the third. Thus an integral rational lift with these residues would give a modulo-four lift.

## Forcing good reduction of the remaining terms

Subtract the matching rational summands from $T$. The integral residual $H$ reduces to the sum of the $k$ unmatched binary terms. Pad the proposed rational scheme to 47 with zero terms if necessary. We give a condition under which every rational decomposition of $H$ into at most $k$ terms reduces, term by term, to the prescribed residual.

In one mode suppose the residual has flattening rank $k$ over the residue field. Let $L_0$ be its $k$-dimensional binary space of slices, regarded as matrices in the other two modes. Test these two conditions:

1. The only nonzero rank-one matrices in $L_0$ are the $k$ prescribed paired factors $P_i=b_i\otimes c_i$.
2. At each $P_i$, the intersection of $L_0$ with $b_i\otimes C+B\otimes c_i$ is exactly the line through $P_i$.

**Proof.** The rational flattening rank is at least $k$ by a unit minor, and at most $k$ by the putative decomposition. Its integral slice image $L$ is saturated: select $k$ slices whose coordinate minor is a unit. Inverting that minor expresses every integral matrix in their rational span as an $R$-linear combination. These slices form a basis of $L$, which reduces to $L_0$.

Each rational rank-one line in this slice space has a primitive integral representative in $L$. If two distinct lines reduce to the same $P_i$, normalize their representatives to have entry one at the same unit coordinate. Divide their difference by the largest common power of two. The resulting integral matrix belongs to $L$ and has nonzero reduction with zero at the normalized entry. Its reduction belongs to $b_i\otimes C+B\otimes c_i$: subtract the vanishing two-by-two minors of the two representatives, divide by that power of two and reduce. These are the linearized rank-one equations at $P_i$ (in bases where $P_i=E_{11}$ they set the complementary block to zero). Condition 2 contradicts the zero pivot and nonzero reduction.

The rational decomposition requires $k$ independent paired matrices. By condition 1 and the preceding injectivity they reduce, after primitive normalization, to the $k$ distinct prescribed lines. Their residues form a basis of $L_0$, so their primitive representatives form an $R$-basis of $L$. The first-mode coefficients of all slices in this basis are integral and reduce to the original binary coefficients by uniqueness. This proves that the entire rational decomposition reduces to the prescribed terms. The modulo-four contradiction now applies.

## Census and construction attempts

If any two factor lists are independent and the third is pairwise nonproportional, the conditions hold. Slice along one independent list and use the other as row basis. The matrices in $L_0$ have rows $\lambda_i c_i$; a rank-one matrix can use only one of these rows. In the tangent space at that row every other row must be proportional to its $c_i$, which rules out nonzero coefficients on those rows too.

All five schemes have 47 distinct nonzero factors in each mode. [The census](specialization.py) identifies subsets dependent in two or more modes by exhaustively splitting binary zero sums into equal sums on disjoint supports. On these subsets it tries all three slicing modes. It enumerates the entire binary slice space for condition 1. For condition 2 it projects both matrix factors modulo the indicated lines and checks that the image dimension is $k-1$; the kernel of the product quotient is the tangent space in condition 2.

| Scheme | Four-sets needing direct test | Four-sets left open | Five-sets needing direct test | Five-sets left open |
|---|---:|---:|---:|---:|
| AT47 | 39 | 0 | 2,115 | 21 |
| KM47 | 19 | 0 | 1,252 | 4 |
| C3 | 20 | 0 | 1,329 | 6 |
| C4 | 27 | 0 | 1,587 | 15 |
| C5 | 12 | 0 | 972 | 0 |

Each of the 46 exceptional five-sets spans four dimensions in every mode. We sought a new binary seed by changing all five terms there. Its four-dimensional slice space contains too few rank-one matrices to span it. Any five-term decomposition must therefore extend this space by one dimension spanned modulo the slice space by a rank-one matrix. The paired factors lie in the two four-dimensional factor spans: in a minimal decomposition the complementary paired matrices in each flattening are independent (otherwise a summand can be absorbed), so the factors span exactly the tensor's own mode span. The [recombination search](recombine.py) enumerates every rank-one matrix from those two spans, builds every corresponding extension, and enumerates its five-element rank-one bases. Only the original decomposition occurs in each case. A separate [rank argument modulo four](pole-test.md) excludes pole cancellation on all 46 exceptional five-sets.

A separate [numerical search](relax.py) assigns signs on each binary support and then varies all three real factor matrices freely for 700 alternating least-squares sweeps. The 15 runs gave minimum Frobenius residual 1.53751291. None reached a candidate for exact verification. [Run output](relax.txt)

Run `python3 mod4.py`, `python3 specialization.py`, and `python3 recombine.py` from this directory. With NumPy installed, `VECLIB_MAXIMUM_THREADS=1 python3 relax.py` reproduces the numerical experiment.
