# 27 · Alon–Jaeger–Tarsi nowhere-zero vectors

**Yes, in every dimension.** Let $F$ be a finite field with at least four elements and $A$ any invertible square matrix over $F$. There is a vector $x$ such that every entry of $x$ and of $Ax$ is nonzero. Guoqing Wang and Wenkai Yang settled the last field, $\mathbb F_5$, and proved the statement with arbitrary coordinate exclusions. Set both forbidden vectors to zero in [Corollary 10](https://hexagonmath.org/pdf/2612.08926v2#page=12). The empty vector handles dimension zero.

[Interactive guide](https://nazeeh111.github.io/research/nowhere-zero/) · [Paper PDF](graded.pdf) · [LaTeX](graded.tex) · [Source archive](graded-arxiv.zip) · [Lean statements](complete/Answers.lean) · [Replay Lean](complete/) · [Exact computations](verification/) · [Audit and credits](verification.md)

## How many choices remain?

[Two bases and one more factor in characteristic five](graded.pdf) asks how small the witness set can be, and what happens after one more exclusion. Assign each input and output coordinate its own forbidden value. Write

$$U_{a,b}(A)=\{x:x_i\ne a_i,\ (Ax)_i\ne b_i\text{ for every }i\}.$$

Over $\mathbb F_5$ these witnesses affinely span the input space. In particular some witness avoids any one prescribed proper affine hyperplane. [Theorem 1.2](graded.pdf#page=2) gives the two smallest distinct counts over all invertible $A$ and all $a,b$. In the last two rows the extra hyperplane also varies. For example, if more than 2,048 vectors remain in dimension eight, at least 2,304 remain.

| Dimension | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum before deletion | 3 | 8 | 24 | 64 | 192 | 512 | 1,536 | 4,096 |
| Next count before deletion | 4 | 9 | 25 | 72 | 200 | 576 | 1,600 | 4,608 |
| Minimum after deletion | 2 | 4 | 12 | 32 | 96 | 256 | 768 | 2,048 |
| Next count after deletion | 3 | 6 | 13 | 36 | 100 | 288 | 800 | 2,304 |

Try the map $(x,y)\mapsto(x+y,x-y)$ with zero forbidden throughout. For each of four nonzero choices of $x$, the only possible values of $y$ are $2x$ and $-2x$. Deleting the line $y=2x$ cuts the eight choices to four. Four independent copies give $8^4=4096$ choices and deleting the line in the first pair leaves $4\cdot8^3=2048$. In odd dimension add a single identity coordinate with 0 forbidden on input and 1 on output. It contributes three choices. In dimension one exclude 2 as well.

Sections 4–8 prove the lower bounds for arbitrary matrices, offsets and hyperplanes. Appendix D gives a second proof through dimension four and characterizes equality at 64. The proof for higher dimensions bounds the affine dimension lost in one deletion, describes small polynomial supports on a product of nonzero field elements and counts relations among the forms. In particular, losing $k\ge2$ affine dimensions costs at least $3k+3$ in rank. Some of the resulting [bounds hold in every dimension](graded.pdf#page=13). The exact minima above stop at eight.

### When is equality possible?

[Appendix E](graded.pdf#page=28) classifies both minima in even dimensions through eight. For the first, $b=Aa$ and independent reorderings of the inputs and outputs must separate the matrix into invertible two-by-two blocks with no zero entries. The next possible count is exactly one eighth larger. The two smallest counts are 8 and 9, 64 and 72, 512 and 576, and 4,096 and 4,608.

At the minimum after a deletion, one pair can influence other outputs. Its influence vanishes on the line that survives in the first pair. For instance, use zero targets and send

$$(x,y,u,v)\longmapsto(x+y,x-y,u+v+\lambda(2x+y),u-v+\mu(2x+y)).$$

Delete $y=2x$. The remaining first pairs have $y=-2x$, so both shifts vanish. As $(\lambda,\mu)$ varies, the ordinary count can be 64, 72 or 76. Exactly 32 remain every time. These are the only possible starting counts for 32 survivors in dimension four. [Explore all 25 shifts](https://nazeeh111.github.io/research/nowhere-zero/#pairs).

[Appendix F](graded.pdf#page=33) deals with odd dimensions. Alongside the ordinary pairs, there is one exceptional block of size one or three. The three-dimensional example in [Figure 6](graded.pdf#page=35) uses the six edges on four vertices. Three consecutive differences give the inputs and the other three differences give the outputs. With one vertex fixed at zero, the four values must be distinct, giving $4\cdot3\cdot2=24$ witnesses. [Try changing the vertex values](https://nazeeh111.github.io/research/nowhere-zero/#vertices).

[Appendix G](graded.pdf#page=39) proves the last row. In each dimension one matrix with one pair of forbidden vectors realizes the two minima together. A second construction realizes both next values together.

## Proof and verification

The [first version](https://github.com/nazeeh111/open-mathematics/blob/dc053c188e907d7dbf1c8ab01386c0c9856841b1/problems/27-alon-jaeger-tarsi/graded.tex) uses Wang and Yang’s cohomology estimate. Add one temporary copy of a vector. If the selected product uses it, express it as a linear combination of unused original vectors. At least one replacement preserves the required nonzero coefficient. This gives the extra factor at five. It covers both ranks 11 and 12 in the [dimension-fifteen reduction](dimension15/) and removes the rank limit. The [saved rational table](dimension15/feasible_line15.json) misses scalar-orbit integrality, constraints on the covariance of the histograms and compatibility of overlapping supports. A [direct count](dimension15/pair-cuts.md) shows the problem even without determinants. A split of fifteen columns can have at most 56 pairs across it, but the table gives more than 85. See the [exact diagnosis](verification.md#the-dimension-fifteen-question).

Amir Jafari’s [Theorem 1.1 in version 3](https://hexagonmath.org/pdf/2612.04439v3#page=1) covers the sharp interpolation degree $q-4$ for all $q\ge4$. His [Corollary 12.3](https://hexagonmath.org/pdf/2612.04439v3#page=36) with $s=2$ includes the same list product statement in characteristic five. [Wang and Yang’s revision](https://hexagonmath.org/pdf/2612.08926v2#page=13) credits both manuscripts, gives sharper information about values of linear forms and determines the first three entries of the ordinary count. [Jonas J. Gebendorfer](https://doi.org/10.13140/RG.2.2.32306.85441) also obtained the list theorem over the five-element field by using one temporary copy.

The [Lean 4.33.1 development](complete/README.md) builds on [yhay81’s formalization](https://github.com/lefttosolve2/open-math-agents/pull/389164). It checks the original and affine matrix results for all the fields in the question, the extra exclusion for any field of order five and the list theorem over `ZMod 5`. It checks [examples attaining both minima](complete/Blocks.lean) and [both next counts](complete/Next.lean) in all eight dimensions. It also verifies [the two sharp lower bounds through dimension four](complete/Sharp.lean) and the arithmetic of the character estimates. The classifications, the gaps above the minima, the lower bounds in dimensions five through eight and the extension to arbitrary coefficient fields of characteristic five have written proofs. The [earlier Lean project outside field order five](formal/Sharp/Field.lean) and [its replay](formal/replay.txt) remain available.

Nazeeh Abdul-Hadi directed the investigation, including the dimension-fifteen starting point, the extra-form question and the verification work. OpenAI Codex developed the arguments here, drafted the paper and wrote the local tests and formal extensions. The [verification record](verification.md) separates the external proofs, the contributions here and the internal reviews.

## Earlier papers and finite cases

[Dividing products and nowhere-zero vectors in dimension twenty-seven](division.pdf) · [LaTeX](division.tex) · [Source and checks](division-arxiv.zip) · [Lean bounds](division/Bounds.lean) · [Coordinate cancellation](division/Coordinate.lean) · [Affine lines](division/Fibres.lean)

**Order 27 over F₅.** The proof uses fourth-degree conditions in a system of eleven checks. In the system of eight checks, a rank calculation on short lists and a geometric exchange argument permit division by successive linear factors. The [replay guide](division/) distinguishes the proof, finite computations and formal coverage.

[Joining annihilator tests and nowhere-zero vectors over the five-element field](joining.pdf) · [LaTeX](joining.tex) · [Source and checks](joining-arxiv.zip) · [Lean row argument](joining/Rows.lean) · [Lean bounds](joining/Counts.lean)

**Witnesses span through order 22 over F₅.** One can require any specified additional nonzero linear form to be nonzero. The same argument excludes blocking lists of 27 forms of rank 12 and 36 forms of rank 17 under the proper-subspace bound. See the [proof and computation guide](joining/).

[Combining columns and nowhere-zero vectors in dimension twenty-six](columns.pdf) · [LaTeX](columns.tex) · [Source and checks](columns-arxiv.zip) · [Lean substitution proof](columns/Combine.lean) · [Coefficient identities](columns/Lower.lean) · [Bounds](columns/Bounds.lean)

**Order 26 over F₅.** For every invertible matrix of order at most 26 and any one forbidden value at each input and output coordinate, some vector avoids them all. The proof combines selected columns with indeterminate coefficients and treats the eleven-, twelve- and thirteen-unit systems by testing shifts of the original code. The [replay guide](columns/) distinguishes the computations, the written arguments and the Lean results.

[Polar forms and one extra linear form in the Alon–Jaeger–Tarsi problem](polar.pdf) · [LaTeX](polar.tex) · [Source and checks](polar-arxiv.zip) · [Lean branching proof](polar/Branch.lean) · [Lean spanning criterion](polar/Witness.lean) · [Lean bounds](polar/Numbers.lean)

**Witnesses span through order 21 over F₅.** For each nonzero row `b` we can choose a witness `x` with `bx ≠ 0`. The same proof excludes covers by 25 forms of rank 11 and 34 forms of rank 16 when each proper subspace of dimension `r` contains at most `2r` forms. The [replay guide](polar/) includes a projected example that passes the polynomial tests but forces a relation of weight three in the original list.

[Cubic conditions and nowhere-zero vectors in dimension twenty-five](cubic.pdf) · [LaTeX](cubic.tex) · [Source and checks](cubic-arxiv.zip) · [Lean certificates](cubic/Verify.lean) · [Derivative equations](cubic/Equations.lean) · [Excess bound](cubic/Excess.lean)

**Order 25 over F₅.** For any invertible matrix `A` and prescribed input and output vectors `a,b`, some `x` has every coordinate of `x−a` and `Ax−b` nonzero. The final projection has nine parity checks. Restricting to three free coordinates gives a polynomial identity that must hold on every shift supplied by the other columns. The surviving configurations either fail simultaneous derivative identities or admit a smaller system of checks. The [replay guide](cubic/) distinguishes the finite searches, the Lean proofs and the tests on actual matrices.

[Exterior contraction and one extra form in the Alon–Jaeger–Tarsi problem](critical.pdf) · [LaTeX](critical.tex) · [Source and checks](critical-arxiv.zip) · [Lean incidence bounds](critical/Blocks.lean) · [Lean arithmetic](critical/Arithmetic.lean)

**One extra form through rank 20.** Given any invertible matrix over F₅ in that range and any nonzero row `b`, one can require `bx ≠ 0` as well as all coordinates of `x` and `Ax` being nonzero. The proof first treats 23 labels of rank 10 and 32 of rank 15 under the restriction of at most twice the dimension in each proper subspace. The [replay guide](critical/) includes the rank-four computation, matrix examples and Lean scope.

[Incidences of short equations and nowhere-zero vectors in dimension twenty-four](incidence.pdf) · [LaTeX](incidence.tex) · [Source and checks](incidence-arxiv.zip) · [Lean certificates](incidence/Verify.lean) · [Trace bound](incidence/TraceBound.lean)

**Order 24 over F₅.** For an invertible matrix `A` and arbitrary vectors `a,b`, there is an `x` with every coordinate of `x−a` and `Ax−b` nonzero. In the two final projections the supports of short parity equations form restricted families of pairs and triples. Using those restrictions and choosing an attainable right side gives at least 93 and 345 solutions of the respective correction problems. The [replay guide](incidence/) covers the six integer certificates, the original matrix tests and the Lean calculations. The full geometric proof at five remains outside Lean.

[Residues on triangles and quartic forms in the Alon–Jaeger–Tarsi problem](residues.pdf) · [LaTeX](residues.tex) · [Source and checks](residues-arxiv.zip) · [Lean arithmetic](residues/Arithmetic.lean)

**One extra form through rank 19.** For any list of nonzero linear forms over F₅ in that range, a common nonzero evaluation exists if every rank-`r` subspace contains at most `2r+1` labels. The proof rules out two smaller covers, then uses a quartic identity for a projection with five groups of four. The [replay guide](residues/) lists the finite checks, including examples tested directly on inputs, outputs and extra forms. [Verification and credits](verification.md) describe the independent reviews and Lean scope.

[Pivots, parity checks and nowhere-zero vectors over the five-element field](pivots.pdf) · [LaTeX](pivots.tex) · [Source and checks](pivots-arxiv.zip) · [Lean arithmetic](pivots/Profiles.lean) · [Lean affine equivalence](pivots/Acceptance.lean)

This earlier proof also gives homogeneous avoidance with one extra form through rank 18. It uses the freedom to change a pivot when a projected code seems feasible. In dimension 23 the last pair of integer certificates gives at least 93 and 388 solutions in the respective seven-check systems. The [replay guide](pivots/) separates the geometric proof, the finite calculations and the Lean statements. [Verification and credits](verification.md) include the independent checks.

### Earlier projection results

[Affine fibres and nowhere-zero vectors over the five-element field](fibres.pdf) · [LaTeX](fibres.tex) · [Source and checks](fibres-arxiv.zip) · [Lean arithmetic](fibres/Profiles.lean)

In a first failure at order 22, no nonzero evaluation could have weight below eight and every two-dimensional subcode would use at least twelve positions. A projection supplied by Wu and Peng would then have one of nineteen parameter triples. In small projections we solve repeated directions first. In the last case we fix two sums of ten variables, each with three allowed values. Each of four further exclusions removes at most 11/45 of the same fibre. Since 4 · 11/45 < 1, a choice remains. The [exact checks](fibres/) include an independent enumeration. The geometric and character-sum arguments are written proofs.

[Collisions in projections and nowhere-zero vectors in dimension twenty-one](collisions.pdf) · [LaTeX](collisions.tex) · [Source and checks](collisions-arxiv.zip) · [Lean arithmetic](collisions/Profiles.lean)

In order 21 a hypothetical failure would have minimum distance at least nine and every two-dimensional subcode would use at least twelve coordinates. The weighted projection lemma of Wu and Peng then leaves two possibilities. In one, three of eight differences can be made zero at once without losing a local label. The other requires thirteen quinary columns in dimension five with every four independent, ruled out by Bouyukliev’s earlier code bound. The [programs](collisions/) replay the finite checks. Lean verifies the projection arithmetic. The geometric argument is in the paper.

[Projections and nowhere-zero vectors over the five-element field](projections.pdf) · [LaTeX](projections.tex) · [Source and checks](projections-arxiv.zip) · [Lean arithmetic](projections/Profiles.lean)

The projection argument also treats two independent lists and one extra form through rank 17 over F₅. A first failure would give a low-dimensional projection with few directions by the weighted root lemma of Wu and Peng. The multiplicities become weights on the code of evaluations vanishing on the contracted subspace. In dimension 20, shortening to fifteen unit positions forces a quinary code of dimension five and distance at least nine in which every four generator columns are independent. The [search](projections/cap.py) excludes this combination. The [verification record](verification.md) distinguishes the arithmetic checked in Lean from the geometric proof.

[Nowhere-zero vectors over the seven-element field](seven.pdf) · [LaTeX](seven.tex) · [Self-contained arXiv package](seven-arxiv.zip) · [Exact checks](seven/check.py)

For any prime p ≥ 7, one may prescribe a forbidden value at every input and output coordinate and avoid two further proper affine hyperplanes. For an irredundant cover of rank r and size m, the paper proves **pʳ hᵐ⁻¹ ≤ pᵐ⁻¹**, where h = (p − 1)/2. Complex weights in a narrow sector cancel a single Fourier frequency. At seven, 7/3 < √7, so a minimal cover cannot consist of just two independent lists. [Wu and Peng](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex) independently prove the affine conclusion without the two additional exclusions by showing a product survives truncation.

### Irredundant covers

[Irredundant coset covers and the Alon–Jaeger–Tarsi problem](generic.pdf) · [LaTeX](generic.tex) · [Self-contained arXiv package](generic-arxiv.zip) · [Checks](generic/) · [Lean replay](formal/)

For an irredundant cover of a vector space over an odd prime field by m affine hyperplanes with normals of rank r, the paper proves **pʳ ≤ 3ᵐ⁻²**. Each frequency has its own open region of Fourier cancellation. A polynomial rank argument makes the resulting span identities simultaneous. Interpolation at squared tangents attains the optimal rank ratio three for every odd prime. At primes at least eleven this also permits two additional proper affine hyperplanes to be avoided.

For every irredundant cover of a finite abelian group G by m ≥ 2 cosets, the index of the intersection of the underlying subgroups is at most **max(2ᵐ⁻¹, 3ᵐ⁻²)**. Equality occurs at m = 2, 3 and 4. The inequality is strict from m = 5 on. This proves the logarithmic cover conjectures of Pyber and Szegedy in the finite abelian setting. [Lean 4](formal/Sharp/Group.lean) checks both index claims. The seven-element paper also proves the strict bound (5/2)ᵐ⁻¹ using an external ternary list theorem. This last bound has a written proof.

### The earlier boundary at five

At five the new ratio 5/2 exceeds √5. Proposition 2.2 of the [seven-element paper](seven.pdf) proves that this ratio is optimal under its narrow-sector condition. The [order-27 proof](division.pdf) uses bounded projection profiles and simultaneous restrictions on the shifts of short codes. The general case now follows from [Wang and Yang](https://hexagonmath.org/pdf/2612.08926v1).

### Earlier matrix constructions

[Positive matrix weights for the Alon–Jaeger–Tarsi problem](matrix-weights.pdf) · [LaTeX](matrix-weights.tex) · [Self-contained arXiv package](matrix-weights-arxiv.zip) · [Exact checks](matrix-weights/)

At **19, 23, 29 and 31**, the earlier systems of positive semidefinite matrix weights prove the affine assertion. For each invertible matrix and each choice of a forbidden value at every input and output coordinate there is a vector avoiding all the forbidden values. The result for primes at least 37 uses the earlier scalar construction of Peng and Wu. In the original problem every forbidden value is zero. The [verification record](verification.md) gives the proofs checked, the scope of Lean and the credits.

## Earlier bounds in small dimensions

[Nowhere-zero vectors and small hyperplane covers over the five-element field](nowhere-zero.pdf) · [LaTeX](nowhere-zero.tex) · [Self-contained arXiv package](nowhere-zero-arxiv.zip) · [Order seventeen](dimension17/README.md) · [One extra form](extra15/README.md) · [Verification and credits](verification.md)

The [preprint](nowhere-zero.pdf) gives the proof from the matrix statement through the finite inequalities. Run `python3 -I -B check_higher.py` here or in the archive’s `anc` directory with Python 3.11 or later. All certificate checks use the standard library. Lean 4 verifies numerical inputs to the paper. The geometric deductions remain informal.

[Small supports and restricted grids in the Alon–Jaeger–Tarsi problem](supports.pdf) · [LaTeX](supports.tex) · [Self-contained arXiv package](supports-arxiv.zip) · [Order-eighteen certificates](pencils/README.md)

A counterexample of order eighteen over F₅ would have minimum graph-code distance nine or ten. Its second and third generalized Hamming weights would be 13–15 and 14–17, respectively. At least **155,004 pencils** and **4,416 three-dimensional subcodes** would have support in the corresponding intervals. The revised paper proves stronger conditional counts in Table 2. The matrix-weight paper now rules out the hypothetical affine covers over 19, 23, 29 and 31 considered in the second paper.

## Structural classes in every dimension

[Cyclic flats and nowhere-zero vectors in positive characteristic](cyclic.pdf) · [LaTeX](cyclic.tex) · [Self-contained arXiv package](cyclic-arxiv.zip) · [Exact examples](cyclic_check.py)

The third paper proves affine avoidance in **every dimension** in characteristic at least five if the labelled coordinate forms and matrix rows have cyclic width at most two or admit a fundamental basis. Here a cyclic flat is a closed set of labels in which removing any one label preserves the rank. Width at most two means these sets can be arranged into two chains under inclusion. A fundamental basis meets each cyclic flat in a spanning set. The proof also yields a permanent with at most two copies of each row. Over Fₚ, input and output lists of sizes s and t suffice whenever s+t ≥ p+2.

For arbitrary matrices the paper gives a sufficient condition in terms of finite chain complexes of the relation space and the evaluation space. This route asks for vanishing of their positive homology in the range of Theorem 2.1. A failure of this test would not certify a counterexample to the matrix problem. A [Lean 4 proof](formal/README.md) verifies the implication from the coefficient in Theorem 1.1 to an actual affine witness, including the homogeneous matrix conclusion. That particular coefficient requires matched minors and exponent sets. The graded proof above uses a different coefficient and leaves the chain-complex criterion separate.

## Earlier literature

Alon and Tarsi proved the assertion over nonprime fields of the stated sizes. Nagy and Pach proved the result for primes above 61 except 79. Their April 2026 note proposes a sufficient group-ring conjecture. The December preprint by [Peng and Wu](https://github.com/zxcipo753/alon-jaeger-tarsi-all-primes-at-least-37/tree/2e069587999e6eb9169818ad57d84a95aedbe86b) proves it for **all primes at least 37**, including 79. The verification record describes the proof check and certificate replay. The [companion preprint by Wu and Peng](https://github.com/zxcipo753/alon-jaeger-tarsi-below-thirty-seven-barriers-and-codes/tree/c0672ffcbff6ce13cbb7d13d96ad0fa08e44a9e6) gives further affine bounds. The papers on matrix weights, coset covers and single-frequency cancellation handle eight of the nine primes left in that work.

The TCSExam authors report a Lean proof in dimension nine over F₅, including a separate rebuild. The [SII MathRSI team](https://github.com/lisresearchgroup/math-rsi/tree/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt) independently reports the homogeneous and affine problems through thirteen. The [order-25 paper](cubic.pdf) extends the range at five. For primes at least seven see also [Wu and Peng](https://doi.org/10.5281/zenodo.25404076) and [Jafari](https://hexagonmath.org/2612.04439). [TCSExam, Appendix F.3](https://moonshotai.github.io/TCSExam/paper/tcsexam.pdf#page=45) [Original paper](https://web.math.princeton.edu/~nalon/PDFS/Publications/A%20nowhere-zero%20point%20in%20linear%20mappings.pdf) · [JEMS theorem](https://ems.press/journals/jems/articles/14298707) · [Group-ring implication](https://arxiv.org/abs/2604.26320) · [Dimension bound](https://www.preprints.org/manuscript/202608.1194) · [Tracked problem and formal statement](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping)

The problem registry marks its nonprime-field reduction R1.H2 as proved. Its source and pinned dependencies were unavailable for an independent Lean rebuild here. The project now has its own [nonprime-field proof in Lean](formal/MatrixWeights/Extension.lean) using the Frobenius argument of Alon and Tarsi. [Registry and reduction](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping)

## Earlier certificates through dimension seventeen

In a least failure of order seventeen over F₅ the code of evaluations has minimum distance at least ten. Its split weight enumerator would require at least **86** circuits of size five. Two such circuits can share at most one position, which allows at most **56**. The [order-seventeen argument](dimension17/README.md) proves one-extra-form avoidance through rank fourteen and excludes a second family of covers in rank twelve.

In a least failure of order sixteen the evaluation distance is at least nine. A split weight inequality then forces at least 60 five-circuits. Two of them would share a pair, whereas the quotient by a suitable plane would turn that overlap into a forbidden short relation. The [order-sixteen proof](dimension16/README.md) gives the counts and the intermediate one-extra-form result through rank thirteen.

For a putative rank-fifteen failure with one extra form, a two-block inequality forces a circuit of size five. A matroid partition makes any such circuit the unique relation on the larger side. A [three-block inequality](extra15/README.md) then requires 45 five-circuits, more than the 43 allowed by counting at each label. The later projection argument proves the extra-form assertion through rank seventeen.

The proof also excludes blocking lists with all proper subspaces of dimension r containing at most 2r labels, for 2m+2 labels in ranks 3–12 and 2m+3 labels in ranks 5–8. Eleven labels in rank four are a genuine exception to the second range. Section 8 of the [paper](nowhere-zero.pdf) classifies this configuration and excludes its lifts in the induction.

### The earlier proof through fifteen

[December 11 preprint](fifteen.pdf) · [Source](fifteen.tex) · [Archived package](fifteen-arxiv.zip)

The [one-extra-form theorem](small-covers/ten_cover.md) was first established through rank twelve. A least compressed cover would have distance at least eight. In rank ten that forces at least 163 five-circuits and an overlap on seven labels. The [split coset certificate](small-covers/distance.md) excludes such a cover. This closes the [order-fifteen reduction](dimension15/README.md), even though the averaged rational constraints there remain feasible. A matrix would also require integral scalar orbits and a positive semidefinite histogram covariance of rank at most one. The saved rational point fails both tests. The general exclusion uses the common realization of overlapping circuits and all extensions in a coset of the local relation code.

The [general descent](prime-descent.md) gives a distance condition for least obstructions to a stronger problem over primes p≥7. The single-frequency argument now handles the matrix question throughout that range.

### Earlier results

Every invertible matrix of order at most fourteen over F₅ admits a nowhere-zero point. This covers all eligible finite fields through dimension fourteen when combined with the nonprime-field theorem and Yu’s bound for primes at least seven. The dimension-fourteen proof excludes six labels of rank four, classifies the possible projections of directions with small support, and compares the inventories of two-by-two submatrices before and after transposition. [Dimension-fourteen proof and exact replay](dimension14/README.md) · [Order thirteen](dimension13/README.md) · [Orders through twelve](split-enumerators.md)

The intermediate order-fifteen argument, under the failure assumption, forces at least 54 five-element circuits, at least 43 split two versus three, and evaluation-code minimum distance at least eight. The strengthened counting system still admits an exact rational point with zero full-support count. [Dimension-fifteen results and replay](dimension15/README.md)

## Other partial arguments

* At n=2^(p−2)+1, every presentation of a counterexample by complementary bases requires a row pair proportional up to coordinatewise signs. The two sign classes must each contain at least three positions. At n=2^(p−2)+2 the pair is still forced, with a descent available for a small sign class. Over F₅, invertibility of the entrywise square of A or its inverse suffices through dimension 11. [Proof from the permanent-rank recurrence](boundary.md)
* In every dimension, a matrix differing from an invertible monomial matrix by rank r has a nowhere-zero point if q ≥ 2r+1. [Proof by conditioning on the rank-r image](low-rank.md)
* A least-dimensional counterexample admits no partition of its labelled forms into two proper spans meeting in a line. [Proof by gluing functionals](separation.md)
* Over F₅, a partial assignment extends across a fresh coordinate whenever it completes at most three rows with nonzero slope in that coordinate. The Lean development checks the adaptive iteration and a matrix extension with three new rows. [Lean source](lean/SparseColumn.lean)

## Reproduction of earlier certificates

Run the following in this directory with Python 3.8+ and Lean 4.19.0 (standard library only).

```sh
python3 split_certificate.py
python3 verify_split.py
python3 verify_relaxation.py
python3 short_pairs.py
python3 check.py
python3 basis_search.py
lean -DwarningAsError=true lean/SparseColumn.lean
(cd lean && lean -o SplitWeights.olean SplitWeights.lean && LEAN_PATH=. lean -DwarningAsError=true SplitCertificate.lean)
```

The program check.py compares complementary-permanent bilinear forms with direct permanents on 5,625 instances and exercises the structural tests on invertible I+cJ examples of orders 9–11. The basis-search script constructs a nine-dimensional matrix for which both original presentations pass the signed-pair tests. Exchanging one input and output form removes every signed pair. The script also finds and multiplies out a witness in the original coordinates. The output columns of check.py are n, c, number of signed pairs, and whether the inverse has nonsingular entrywise square. Lean checks `AJT.solveStages` and `AJT.extendMatrix` with `propext` only. It uses arithmetic on Fin 5. The [split certificate](lean/SplitCertificate.lean) independently computes the three integer bounds by Lean kernel reduction and proves the bound for entries represented with a common positive denominator. Run the Lean checks with 4.19.0. The [formal graph transform](lean/GraphTransform.lean) proves the split MacWilliams identity for the actual weight counts of every rectangular F₅ matrix and its transpose. The [table comparison](lean/CoefficientBridge.lean) identifies its coefficients with the certificate formula through dimension thirteen. The geometric descent and its application to the support exclusions are proved in prose. The bounded theorem over the five-element field still has no end-to-end Lean proof here. The all-dimensional result outside size 5 has a [separate Lean proof](formal/). The order-fourteen arithmetic, matrix transform and block classification also have [Lean checks](dimension14/README.md#lean-419-replay). The dimension-thirteen certificate numerator is independently kernel-checked in 42 parts, with no axioms in the joined equality. The replay is documented in the [order-thirteen proof](dimension13/README.md). The embedded [certificate data](lean/SplitWeights.lean) can be regenerated with `python3 lean/emit_split.py certificates/n10.json certificates/n11.json certificates/n12.json`.

The earlier dimension-fourteen rational point survives the previous histogram moment tests. Its dual column pair on four coordinates violates the uniform-restriction result. [Geometric exclusion](dimension14/geometry.md) The row-pair and square tests are necessary conditions for failure. Passing them supplies no counterexample certificate. The [graded proof](graded.pdf) excludes blocking lists satisfying the required subspace bounds in all ranks.
