# Mixing paired products from several 48-product schemes

The [sharper slice count](slice-budget.md) raises the required number of outside products to five.

**Partial result.** Choose any fixed finite list of the DPS scheme and the archived Cloudroom shear at parameter 2, with repetitions allowed. Independently change the three matrix bases of each scheme. On a nonempty Zariski-open set of these choices, the cheapest square multiplication algorithm using the resulting pool of paired left/right input forms has exactly **48 products**. Each chosen product may have an arbitrary output matrix. The assertion concerns whole pairs from the pool. Recombining a left form from one pair with a right form from another, or choosing exceptional relative changes of basis, can escape the proof.

The aligned pair has a separate obstruction. Its two first-input dictionaries share 44 projective lines, giving 52 in total. Every one of these 52 satisfies the same rank-plus-probe equality in the [original dictionary proof](../factor-dictionary.md). This excludes 47 for that union even with both the right forms and the outputs unrestricted. [Exact computations](mixed_pool.py) · [Results](mixed-pool.txt)

## A dimension budget for one source

Let $T$ be the 16-dimensional space of output slices of the target inside the 256-dimensional space of bilinear forms in the two inputs. A source provides 48 independent paired forms $p_i=u_i\otimes v_i$, with output coefficients $w_i$. Each source spans $T$ in the sense that $T\subseteq\operatorname{span}(p_i)$. Its 48 output vectors partition into three bases of the 16-dimensional output space, as certified by the listed nonzero determinants modulo 101. Normalizing a factor line leaves these basis tests unchanged. An invertible matrix basis change also preserves them.

Choose $n$ distinct pairs from one source and let $D$ be the intersection of their span with $T$. Every element of $D$ is a slice indexed by an output functional $f$ and has unique paired coefficients $f(w_i)$. They vanish off the selection. Evaluation on each of the three output bases is injective on the functionals indexing $D$. Hence each basis contains at least $\dim D$ selected slots and $3\dim D\le n$. [Lean 4 support-counting lemma](../restriction/lean/Pool.lean)

## Separating the contributions of the sources

Write $\pi$ for the quotient by $T$. When the images of the selected spans under $\pi$ form a direct sum, a sum of selected vectors belongs to $T$ only when every source's contribution already belongs to $T$. Its dimension inside $T$ is therefore at most $\sum_i n_i/3$. An algorithm must span all 16 slice dimensions. At most 47 selected pairs cannot do so. Repeated terms with the same pair can be merged. Using any one complete source attains 48.

For seven full sources of any of the eight possible type counts, the checker constructs rational changes of basis with combined paired-span dimension 240. Specifically it evaluates the coefficient forms on inputs $XAY^{-1},YBZ^{-1}$ for integer matrices invertible modulo 101. The output is corrected by $X^{-1}$ and $Z$. Its modular rank of 240 is a rational lower bound. Containment of $T$ in each source span gives the matching upper bound $16+7(48-16)=240$. Equality both proves independence within each source and certifies directness of their seven 32-dimensional quotient images. The nonvanishing minors give a nonempty Zariski-open condition. Permuting the sources or taking a subcollection covers every ordered list of at most seven sources.

For any fixed selection of at most 47 slots, at most seven sources contribute six or more slots. Place these sources as just proved. Introduce each remaining source separately. Its selected quotient subspace has dimension $d\le5$. Write $e$ for the accumulated quotient dimension, bounded by 46 before a nonempty addition.

Over the complex numbers, the quotient representation for the three changes of basis is the outer tensor product of two four-dimensional exterior-index spaces (standard or dual) and the 15-dimensional trace-zero endomorphisms of the middle space. Indeed the paired space has both middle indices and splits their endomorphism space into scalars and trace-zero matrices. The scalar summand is exactly $T$. The quotient is irreducible for $U(4)^3$: the standard and dual representations are irreducible, and conjugation on trace-zero complex matrices is irreducible since $\mathfrak{sl}_4(\mathbb C)$ is simple. Independent group factors preserve irreducibility of their outer tensor product.

Use an invariant Hermitian metric. Averaging the orthogonal projector onto the moving subspace over the compact group gives $(d/240)I$ by Schur's lemma and its trace. The average trace of its product with the projector onto the previous space is $de/240<1$. That trace is at least the dimension of the intersection. Some placement therefore gives zero intersection. This is the nonvanishing of a minor, so the set of good complex changes is Zariski open and nonempty.

For a fixed finite list there are finitely many selections of at most 47 slots. The product of general linear groups is irreducible, so these nonempty open conditions hold simultaneously on a nonempty open set. The matrices and rank conditions are defined over the rationals, which are Zariski dense here. This proves the claim for generic rational choices. It supplies no universal lower bound on rational matrix multiplication. Independent reviewers checked the dimension argument and separately reproduced the seven-source ranks.

## Arbitrary simple products in the span of two DPS copies

There is a stronger conclusion for two independently placed DPS copies. Generically, their combined 80-dimensional paired-input span $S$ contains exactly the 96 supplied projective rank-one points, even over the complex numbers. At least **three nonzero products** in a rational scheme of length at most 47 would have to lie outside $S$. Zero terms can always be discarded.

Here is the finite certificate behind the rank-one statement. Use 80 independent paired matrices as a basis of $S$. The quadratic two-by-two minors of a matrix in $S$ define a linear map out of the 3,240-dimensional symmetric square of the coordinate space. The 96 supplied coordinate squares are independent and in its kernel. A [modular elimination](mixed_locus.py) has rank **3,144** for the left/right pairing (mode 3), so those 96 squares span the kernel. Nonzero witnessed minors lift to characteristic zero. Independence and the matching kernel upper bound are nonempty open conditions on the placements. [Run output](mixed-locus.txt)

For clarity, a linear span of point squares can contain further squares in general. Here each side's 48 coordinate vectors are independent, and each vector from either side lies outside the opposite full span, by the same rank certificate. Suppose a square equals a linear combination of supplied squares with nonzero support counts $p,q$. Write the combination as $V D V^t$ with $D$ diagonal nonsingular on the support. If only one side occurs, its rank equals the support size. If both occur, $\operatorname{rank}V\ge\max(p,q)+1$. Sylvester's inequality gives rank at least $2\operatorname{rank}V-p-q\ge2$. Thus every square of rank one in the kernel is one of the supplied directions. This proves the stronger claim together with the two-source dimension bound.

To see why two outside terms also fail, strengthen the dimension budget for a proper nonempty selection of $n$ slots. For any subset $J$ of the 48 outputs, $|J|\le3\operatorname{rank}(J)$. Equality would require all three bases to meet $J$ in exactly its rank. Whenever two entries in different bases can be exchanged while preserving both bases, equality would force them to have the same membership in $J$. The [exchange graph](output_exchanges.py) is connected for each seed. Thus every proper nonempty subset satisfies strict inequality. For a selection of $n$ slots take $J$ to be the omitted outputs. Then $\dim D=16-\operatorname{rank}(J)<n/3$. [Exact exchange counts](output-exchanges.txt)

If a scheme uses exactly two nonzero terms outside $S$, projecting the identity modulo $S$ forces their output vectors to be proportional. Contract the output with the 15-dimensional space of functionals killing that common direction. This yields 15 independent target slices supported on at most 45 pooled lines. Each nonempty contributing source has a proper selection, so directness in the quotient and the strict dimension budget put fewer than 15 dimensions of $T$ in their combined span. This is impossible. A single outside term could not cancel modulo $S$ at all. Similarly, if exactly three terms escape, their three projected pair directions must span only one dimension: a projected span of dimension at least two would force the three output vectors to span at most one dimension and leave 15 slices supported on at most 44 pooled lines.

## A family of exceptional changes

Fix an ordered pair of distinct internal indices $a,b$. From an original slot $u,v$ allow a left factor in the span of $u,\dot u$ and independently a right factor in the span of $v,\dot v$, with
$$
 \dot u_{ij}=-\delta_{ja}u_{ib},\qquad \dot v_{ij}=\delta_{ib}v_{aj}.
$$
These directions come from a middle elementary shear. Rational coefficients may differ between slots and between the two factors of a slot, even when no single matrix change realizes the choices.

Quotient the paired space by the span of every $\dot u\otimes v$, $u\otimes\dot v$ and $\dot u\otimes\dot v$ from all 48 slots. Each permitted pair now maps to a multiple of its slot's original pair. If the 48 originals remain independent, all 48 labels are necessary because every original output vector is nonzero. In each of the 24 cases the perturbations span 44 dimensions and all 48 original pairs remain independent modulo that space. The [exact rational checker](mixed_shears.py) computes these dimensions for both seeds and all twelve ordered directions. [Dimension table](mixed-shears.txt)

## Reproduction

From this directory run the following with Python 3. The first command verifies both original schemes on all 4,096 coefficients. The second uses sparse rational elimination. The Lean lemma checks the support-counting step; the genericity and group-representation arguments are the mathematical proof above.

```sh
python3 mixed_pool.py
python3 mixed_shears.py
python3 mixed_locus.py --mode 3
python3 output_exchanges.py
```
