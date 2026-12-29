# Alon–Jaeger–Tarsi verification and credits

## Resolution and revision check, 29 December 2026

**The original question has a positive answer in every dimension.** [Guoqing Wang and Wenkai Yang, version 1](https://hexagonmath.org/pdf/2612.08926v1), Theorem 1, settles the five-element field. Their [Corollary 10 in version 2](https://hexagonmath.org/pdf/2612.08926v2#page=12) allows arbitrary forbidden vectors $a,b$ over every finite field of order at least four. Take $a=b=0$. This gives the requested conclusion for the original $A$. Dimension zero is immediate. There is no search or certificate attached to their mathematical proof.

### Who proved what

1. The original universal result belongs to Wang and Yang. Their introduction cites Nazeeh Abdul-Hadi’s earlier structural and finite-dimensional results, including dimension 27 and the seven-element field. The reduction in dimension fifteen was an earlier step in that investigation.
2. The [27 December version of this paper](https://github.com/nazeeh111/open-mathematics/blob/dc053c188e907d7dbf1c8ab01386c0c9856841b1/problems/27-alon-jaeger-tarsi/graded.tex) then used their cohomology estimate to prove the one-additional-factor statement and interpolation at five. Wang and Yang explicitly attribute the [interpolation and count](https://hexagonmath.org/pdf/2612.08926v2#page=13) and the [use of the first version to prove the product statement](https://hexagonmath.org/pdf/2612.08926v2#page=14) to the relevant theorems of this manuscript, also citing Amir Jafari.
3. [Jafari’s version 1](https://hexagonmath.org/pdf/2612.04439v1) gave the sharp interpolation result outside order five. His [version 2](https://hexagonmath.org/pdf/2612.04439v2), Theorem 1.1 and Corollary 3.4, covers all field orders in the question and the characteristic-five product criterion. For a sublist the integer excess of its size over twice its rank is less than two exactly when it is at most one. Taking all labels in a given subspace gives the subspace formulation, and conversely using the span of a sublist gives the rank formulation. [Version 3](https://hexagonmath.org/pdf/2612.04439v3) retains Theorem 1.1 and gives the product criterion in Corollary 12.3. Wang and Yang cite version 2. We claim no exclusive priority for these overlapping results.
4. [Jonas J. Gebendorfer’s 27 December preprint](https://doi.org/10.13140/RG.2.2.32306.85441) also gives the list theorem over the five-element field. His Lemma 2 removes copies by scalar differentiation, using the Wang–Yang estimate. For deficiency one, Proposition 3 stops with one extra copy. The complement still spans, so one unused original position can replace it. We compared his Theorem 1 and the proof with the first version here. Both versions of this argument appeared on 27 December. The dates and shared method alone do not establish priority or dependence. The paper here additionally treats other coefficient fields of characteristic five, also covered by Jafari.
5. Wang and Yang’s revised Theorem 11 bounds the number of values taken by a nonzero linear form, and their Corollary 12 determines the ordinary minimum through dimension three. The [revised paper here](graded.pdf) develops the affine hull and multiplicative grid arguments, then determines both minima through dimension eight. Appendices E–G classify equality for both minima, determine the next distinct counts in both settings and give the distribution of ordinary counts among minimizing deletions. It credits their block examples and uses known grid bounds. The two versions of the manuscript keep the numbering of Theorems 1.1 and 2.1.

### Independent formal check

The public [Left to Solve proof by yhay81](https://github.com/lefttosolve2/open-math-agents/pull/389164) was merged on 27 December at 23:37 UTC. Its author reports using Antigravity with Gemini. The [public check](https://github.com/lefttosolve2/open-math-agents/actions/runs/52179997973/job/161354909315) and [source at the merge](https://github.com/lefttosolve2/open-math-agents/blob/15bebe1643f6bbf5b1bcf75efe63c018504393c8/proofs/opg-a-nowhere-zero-point-in-a-linear-mapping.lean) are distinct from the local replay. The Git blob is `ac486e8c8aad1d6cc2087ddc1d9b840e870a2b8d`. The file has SHA-256 `74d6b1934dbd8bf19c18bd983c421b87a257798e1c6771a7388452bf5fe3a3c1`.

For the local check we removed the platform-specific import and wrapper, retained the mathematical declarations, and restated the goal directly. [Original.lean](complete/Original.lean) eliminates the auxiliary vector from the public theorem and assembles the affine case from its component results. [Answers.lean](complete/Answers.lean) states the original problem with an invertible matrix and the stronger assertion at field order five. The transformation is reversible and [checked against the upstream bytes](complete/partition.py). The [proof map and replay](complete/) give the exact dependencies, where the new selection proof enters and how each axiom report is checked.

The [105 axiom reports](complete/axioms.txt) come from a local build of 30 units with Lean 4.33.1. The reports for `NowhereZero.answer`, `NowhereZero.affine` and `NowhereZero.five_extra` use propositional extensionality, classical choice and soundness of the quotient construction. The dependency lists contain no problem-specific axioms. We also replayed the compiled units with `leanchecker`, which checks the declarations in each module against its imports. This step uses the installed Lean and mathlib dependencies. We tested the report checker with five damaged versions of each of the 24 local module logs. It rejected all 120, including deleted and duplicated reports and unexpected axioms.

### What was checked

We compared the original formulation with [Alon and Tarsi](https://doi.org/10.1007/BF02125351) and with the [public formalization discussion](https://github.com/google-deepmind/formal-conjectures/pull/11252). The [December 26 errata thread](https://github.com/BoundlessResearch/OpenProblems/issues/1151) correctly identified five as the remaining field at that time. That thread predates the Wang–Yang preprint. The review included the problem's [public thread and statement](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping), recent papers on Hexagon and arXiv, recent GitHub issues, commits and repositories, and the branches of this repository. Searches covered graded injectivity, witness counts, affine spanning, small supports on multiplicative grids, matrix choosability and irredundant covers. In the sources checked we found no earlier determination of both minima, the equality cases and the next counts through dimension eight. This is a bounded search, and the earlier statement about missing interpolation at five is superseded by the revisions above. We make no claim about journal acceptance or external refereeing.

| Source inspected | Versioned PDF SHA-256 | Downloaded source archive SHA-256 |
|---|---|---|
| [Wang and Yang](https://hexagonmath.org/2612.08926v1) · [source](https://hexagonmath.org/src/2612.08926v1) | `ff8ca6d2c12117902aa1ae840d7c95f56efb508f05e4717d2ad2ea88448f5f6f` | `01a366a0cfd31e33ba49e7d107c20868e81c5e446032242dad5fa1c30087f878` |
| [Jafari](https://hexagonmath.org/2612.04439v1) · [source](https://hexagonmath.org/src/2612.04439v1) | `7cf6e28f60869f146c2005ca3bb294587efacae32caf9c33c1ef679848e5ecb9` | `a7f957cc8694e2dc0232fda37f0c035766bc2925038183b26775f25e6a41e7d3` |
| [Wang and Yang, v2](https://hexagonmath.org/2612.08926v2) · [source](https://hexagonmath.org/src/2612.08926v2) | `e8e382010597658849f0c4ebcae2f579371d6a1540fa53d29657b417eeaf7f1e` | `e89202476b4e92e0a6ed2c70b20e62c6827f4302be8ef9a6596056c3e9856b69` |
| [Jafari, v2](https://hexagonmath.org/2612.04439v2) · [source](https://hexagonmath.org/src/2612.04439v2) | `4359d615dd83bb57ca53047fae97a0b02284875a69dc5a34cebcb9430fbdff11` | `b8d74fdc01e53b9496ab180bd0752ffde5085cf3de3057d3e15f0818702af512` |
| [Jafari, v3](https://hexagonmath.org/2612.04439v3) · [source](https://hexagonmath.org/src/2612.04439v3) | `fd157a9e74aec2fdd88edaf3782be527bf0d8706b0c251262da3789ba5d1b596` | `83995eb549bd0c93645714c56c7071ada390d4695313a5cec184210bb9dc459a` |

The unversioned PDFs first matched both v2 downloads on 28 December. The final comparison that day returned Wang and Yang v2 and Jafari v3, identical to their respective versioned PDFs. We used the names on the papers. In Wang and Yang’s v1 both the PDF and the TeX name **Guoqing Wang and Wenkai Yang**. The Hexagon citation metadata listed Wang alone when checked. The archive supplies one TeX file. Rebuilding it with shell escape disabled reproduced the extracted text on all 13 pages after removing the portal stamp and whitespace. The proof requires no computational certificates.

Jafari's v1 source includes `Graded_Injectivity.tex` and `anc/ai-provenance/verify.py`. Its launcher calls eleven scripts under `checks/` that the downloaded archive omits. The final section explicitly states that Theorem 1.1 is independent of those computations. We checked the two-basis proof and ran [independent enumeration](verification/check_interpolation.py) covering the relevant order-two cases at four and seven, also testing eight. No claim is made to have run the absent scripts or verified all other results of the paper.

### Jafari’s third version

The [43-page version](https://hexagonmath.org/pdf/2612.04439v3) appeared during the release checks. We use the title on the paper and in its source, *Graded injectivity for products of bases and the Alon–Jaeger–Tarsi problem*. We compared the statements, the reduction to the case at five and the numerical consequences. This comparison does not depend on an assumption that every theorem in the new version is correct.

* [Theorem 1.1](https://hexagonmath.org/pdf/2612.04439v3#page=1) retains the interpolation degree and both counting bounds. The space of forms in Section 1.1 is over any field of characteristic $p$, and repetitions count. In [Corollary 12.3](https://hexagonmath.org/pdf/2612.04439v3#page=36) put $s=2$. Then $p=3s-1=5$ and the power of the product is one. The hypothesis $m_2(D)\le1$ is precisely the one-extra-form list bound. In the preceding Corollary 12.2 the numerical checks are $5>2(2-1)2$ and $5\ge(2+1)2-1$. [Corollary 13.3](https://hexagonmath.org/pdf/2612.04439v3#page=39) also covers the trace example. Take $q=5$, $r=2$ and $t=Q/5$ to obtain the degree $Q-3t-1=2t-1$.
* For comparison, use [Proposition 2.1](https://hexagonmath.org/pdf/2612.04439v3#page=5) with $Q=5$, two bases, one exclusion per coordinate and degree $d$. Write $2n+d=4u+v$ with $0\le v<4$. The bound $(5-v)5^{n-u-1}$ at $d=0$ gives $3,5,15,25,75,125,375,625$ in dimensions one through eight. At $d=1$, compare a defining affine equation with zero to obtain $2,4,10,20,50,100,250,500$ after deletion. These estimates leave room for the sharp counts here. The classification in his Theorem F concerns primes at least seven.

### Audit of Wang and Yang’s first version

The proof uses lists with multiplicities. Here $3E$ has three separately selectable copies of each label. An added copy changes the scalar list by **one**. The deficiency $d$ is computed on the untripled list. We checked these distinctions in the following steps of the [primary source](https://hexagonmath.org/pdf/2612.08926v1).

1. **Central spaces and the one-copy quotient, Lemmas 2–3.** A generating product leaves unused positions spanning the ambient space. This implies all transverse degree bounds. Conversely reduce by a selected vector, lift products leaving it unused and divide the remainder by it. At hyperplanes missing the vector the transverse degree drops by exactly one. The simultaneous quotient map reads the newly permitted leading coefficients. To lift a coefficient at one hyperplane use the product of all actual old copies outside it, normalized there. At every other hyperplane the old bound follows from the inside test on the intersection. Thus the quotient is a direct sum with the indicated interior differentials. At a fixed weight $w$, adding $w+1$ copies suffices for saturation. The unrestricted one-variable complex contributes in positive exterior degree only at weights at least five.
2. **Least-rank argument, Theorem 4.** Write $\varepsilon=2j-2w/5-d$ and let $Q$ count labels outside the test hyperplane. For $5\nmid w$, the possible offending coefficient of the Euler primitive has inside excess at least $\varepsilon+Q/5$. The lower-rank estimate makes it exact, and the one-copy lift corrects it without changing the other leading coefficients. Consequently $5\mid w$ and $\varepsilon\ge1$. A coloop contributes at most $4/5$ to the cohomological score and one to deficiency. Deleting a label and restoring its three copies gives surjections in exterior degree $j$. This rules out a hyperplane missing just two labels.
3. **The equality case.** For transverse exterior degree one the restoration test in quotient degree $j$ gives at least $\varepsilon+(Q-4+2t)/5$. In the saturation test the quotient degree is $j-1$ and the bound is $\varepsilon+(Q+2t-8)/5$. Here $t$ counts individual additions. The other exterior choice increases each bound by $8/5$. A nonzero connecting map therefore requires $\varepsilon=1$, $Q=3$, $t=0$ and equality in the restriction estimate. Every nonzero direction must be missed by such a hyperplane. Supermodularity and the intersection of the deficiency maximizers give sparsity.
4. **The relative and interpolation steps, Lemmas 5–6 and Proposition 7.** Relative saturation outside the largest tight subspace lowers projected deficiency. It gives representatives annihilated by wedging with the chosen differential. The next-weight Euler correction leaves only hyperplanes missing two labels. The recursion on a direction space of dimension $b$ uses the polynomial statement at $b-1$ before the representative statement at $b$. In the degree-five parameter quotient the two middle coefficients must sum to zero. If the surviving coefficients are $O_{23}$ and $O_{32}$, the relative error is $(u-v)O_{23}$. Adjoining $u-v$ lowers deficiency, making the error exact at the required smaller rank. The three-point interpolation correction has the negative wedge sign dictated by the product rule. The weighted quintic identity selects precisely the powers two and three.
5. **Closed lift, Lemma 8.** Multiplication by the sum of the three parameters from degree four to five has rank 11 between spaces of dimension 12. Only a section on its image is used. The next residual lies in the annihilator of that sum. Inside primitives remove degrees through eight. At degree nine the excess is zero, so one must pass to the list with an added difference. There the excess is one. Expanding the difference using the original outside labels gives central coefficients, and the converted lift has the required exterior degree and weight. The lift kills the connecting map. The last cases use either no nonzero tight space or a minimal one of dimension one or greater. These cases exhaust the possibilities.
6. **Return to the matrix, Corollary 9 and Theorem 1.** For $B=[-A\mid I]$ each quotient of dimension $c$ receives at least $2c$ nonzero columns. The deficiency-zero surjection in top degree supplies a product of $4n$ columns using at most three copies per label, with nonzero coefficient at $\prod_i X_i^4$. Transposing the exponent arrays multiplies that coefficient by $(4!)^n/\prod_i s_i!$. The indicator $\prod_i(1-((Bz)_i-c_i)^4)$ contributes a further $(-1)^n$. Reduction by $z_i^4-1$ lowers total degree, so the coefficient survives. Interpolation gives an everywhere nonzero $z=(u,v)$ with $v-Au=Aa-b$. Then $x=a+u$ satisfies $x-a=u$ and $Ax-b=v$. This sign and the original componentwise inequalities are both checked in the independent computations.
7. **All fields, Corollary 10.** At primes $p\ge7$ the proof uses $p-2$ copies. With $Q\ge3$ the saturation bound in the least-rank argument is at least $2-10/p>0$, so no characteristic-five lift is needed. For a proper prime power $q$ of characteristic $p$, an invertible substitution preserves the ideal of $p$th powers. The row product therefore has a nonzero term with every exponent below $p$. Reduction on the input grids of size $q-1\ge p$ preserves that top term. The repository also has an [independent Lean proof outside order five](formal/Sharp/Field.lean).

### Audit of the extension and its dependencies

[Jafari's Corollary 4.3](https://hexagonmath.org/pdf/2612.04439v1#page=14) covers two bases for truncation $Q\ge7$ over any field of the appropriate characteristic. In the proof through Section 4, successive Koszul lifts of a hypothetical relation detect a nonzero class at exterior degree $s$, face degree $s-1$ and polynomial degree $N+d'-sQ$. The shortest lift cannot end in a boundary. We checked the two filtrations of the modified cone at a prescribed direction. Faces that span the direction give the circuit alternative, with a degree shift in the kernel case. Choosing a quotient before the reductions controls mergers by the cost $\min(a+1,4)$. A highest-priority surviving representative of each nonzero final class cannot have been removed as a lower-priority parallel label. The resulting bound is $d'\ge Q-3+(s-1)(Q-7)$, which contradicts $d'\le Q-4$. The separate characteristic-two determinant argument covers $Q=4$. At five the last inequality alone leaves a gap.

Here is how [Theorem 2.1](graded.pdf#page=3) fills that gap in the argument from the first versions.

* A list $M$ with at most $2\dim S+1$ labelled vectors per subspace gives a relation matrix $B$ whose kernel is the space of simultaneous evaluations. Its columns, after dropping zeros, have deficiency at most one. Indeed the codimension $c$ of a test space is at most the number of outside labels minus their rank in $M$. Each hyperplane misses at least two labels since a relation on one nonzero vector is impossible.
* For deficiency one, choose a vector outside the largest deficiency maximizer. The projection has deficiency zero. **Start with one additional copy** before applying the saturation argument to $3E$. In the top-degree quotient the excess is at least $(Q+2t-3)/5>0$ because $Q\ge2$ and $t\ge1$. If the selected product uses the new copy, the unused original positions span. Expanding that factor in the unused vectors produces a replacement with nonzero coefficient. The final product need not leave a spanning complement.
* The multinomial comparison makes the product of all the coordinate variables times the fourth powers of the relation rows nonzero modulo fifth powers. In coordinates beginning with the independent relation rows, their fourth powers kill exactly the ideal they generate. Restriction to the evaluation space proves nonvanishing of the original list product. Appending any nonzero linear form to two bases is permitted by the subspace bound.
* We checked the use of the cohomology input over arbitrary characteristic-five fields. The nonzero hyperplane summands and offending Euler coefficients are confined to hyperplanes spanned by old labels. The interpolation identity uses the five-element prime subfield. These observations also handle infinite or imperfect coefficient fields. The finite-field indicator used for avoidance plays no role in this extension of the algebraic statement.
* The sharp degree for $Q=5^a$ with up to $Q/5$ forbidden values per form is $2Q/5-1$ in dimensions at least two. This applies [Jafari's scaling and trace argument](https://hexagonmath.org/pdf/2612.04439v1) to the new characteristic-five input. At $Q=25$ the trace example gives 200 allowed points. Evaluation has rank 55 out of 55 through degree nine and 65 out of 66 through degree ten.

The direct proof for primes at least seven uses [the earlier Fourier estimate](seven.pdf) with a fourth moment inequality. The proof for proper extensions uses the last Frobenius power below the field order. These are alternative arguments for results covered by Jafari. The deletion count and the loss of interpolation degree for lists are instances of his Section 10.

### The dimension-fifteen question

The [dimension-fourteen theorem](dimension14/README.md) made a putative order-fifteen failure minimal. The [order-fifteen reduction](dimension15/README.md) then required failure of a one-extra-form assertion in rank 11 or 12. Theorem 2.1 above now excludes both ranks directly. For each such list the product is nonzero modulo fifth powers. Its top coefficient survives reduction on the five-element grid even after affine shifts. This also rules out every higher rank under the same list bound.

The [shortest obstruction](dimension15/pair-cuts.md) uses just the original unordered pairs of columns. Group them according to whether their weight lies in $\{4,10,14\}$ on the dual side. A group of size $c$ gives $c(15-c)\le56$ crossing pairs. The saved mean exceeds 85. On the primal side use weight nine. There is no weight-nine pair, so at most one such column can occur in any positively weighted presentation. Its fourteen possible partners cannot supply the reported mean of more than 25 crossing pairs. Both tests are instances of the [earlier integer histogram condition](dimension13/histogram14.py). The [Python reader](dimension15/pair_cuts.py) and a separate implementation obtained the same positive excesses and checked both marginal identities. [PairCuts.lean](dimension15/PairCuts.lean) verifies the impossibility of both rational averages from the supplied fractions, separately from the 30-unit matrix proof. All four declarations checked in this small file have empty axiom lists.

The [rational point](dimension15/feasible_line15.json) passes the linear averages and all 354 occupancy inequalities but cannot be realized. Nonzero scalar orbits force even integral symmetrized shell counts. The table's $W_{1,7}$ is fractional. If $c,d$ are the weight histograms of the columns of $A,A^{-1}$, the covariance of their equally weighted mixture is $(c-d)(c-d)^{\mathsf{T}}/4$. It must be positive semidefinite of rank at most one, with the analogous constraint for the transposes. The saved point has negative principal determinants on bins $(7,9)$ of $W$ and $(4,5)$ of $V$. The [older finite exclusion](small-covers/distance.md) uses additional requirements from common supports of overlapping circuits and complete cosets of the local relation space. A fresh replay regenerated 709 charts from 210 forests, recovered the order-14 lower bound and the order-15 circuit bounds, then reran the private-witness, short-dependence and distance certificates. The independent distance calculation reproduced the same split numerator. Those checks distinguish rejection of one relaxation point from exclusion of every matrix.

### Audit of the sharp counts

The quantities $N_n$ and $R_n$ minimize the number of witnesses before and after one further proper affine hyperplane is excluded. The minimum is over **all** invertible matrices and coordinate offsets. Each independent block $(x,y)\mapsto(x+y,x-y)$ contributes eight choices before deletion and four outside $y=2x$. This attains the two stated values in each even dimension. The independent one-coordinate block supplies three choices for odd dimensions. The lower bounds require additional arguments.

* **Affine hull.** An inclusion-minimal list forcing all allowed points into their original affine hull has a private point for every retained label. Factoring the polynomial on that hull reduces the borderline cases to degree at most three. Separate reviews checked the exceptional cubic restrictions and the incompatibility of three overlapping triples without a common pair. In the repair argument a one-, two- or three-dimensional column space cannot contain 4, 9 or 19 available copies, respectively. The restriction to positive dimension matters, since the empty selection in dimension zero has coefficient one. The result bounds a codimension $k\ge2$ by $3k+3\le\operatorname{rank} M$.
* **Small supports.** Three fiber moments force the support to be an affine graph below a strict weight threshold. The third figure shows why the endpoint is excluded. The count uses the [linear-form formula of Jaramillo-Velez, López and Pitones](https://arxiv.org/pdf/2112.07085#page=10) and [Beelen and Datta’s Theorem 4.6](https://arxiv.org/pdf/1706.02114#page=8) with the exponent tuples in descending lexicographic order.
* **Lower-dimensional reductions.** Separate checks followed restriction, consistency and homogenization in each branch. [An explicit cyclic example](verification/check_scope.py) rules out applying the seventh-dimensional consistency estimate at subspace rank one. Its uses in the corrected proof start at rank two. [The order-four enumeration](verification/check_four.py) independently reproduces the minimum 64 before deletion.
* **Short relations.** The twelve rows in Table 2 use 98 substitutions. The seventeen-label calculation has fourteen further entries. For three times the number of witnesses the corrections, indexed by the number of zeros from 0 to 13, are nine zeros followed by $3,9,35,-31,-54$. Keeping both negative entries is essential. Let $A_j$ count projective relations of weight $j$. On each of the 136 pairs of positions let $r,s$ be the numbers of four- and five-term supports through it. Applying $\binom{2r+s}{2}\ge 5(2r+s)-15$ and grouping the remaining pairs by their union gives $54A_4+35A_5\le2040+24A_6+9A_7+3A_8$. The constant for $3N$ is $19903252622/1953125>10190$. Hence $3N>8150$ and $N\ge2717$ in this branch. [Direct counting and inclusion–exclusion](verification/check_eight.py) agree on the full seventeen-label example. [Separate checks](verification/check_second.py) also enumerate every possible zero profile for a six-point projective line on each union size.

[Appendix D](graded.pdf#page=26) gives an independent route to 64 in dimension four. If one row misses two columns and every column occurs at least three times, count a failed test twice by restoring each forbidden input in turn. The resulting saving is eight points in each of at least two rows. If both the matrix and its inverse have at most one zero per row, count ordered pairs of failures to get at least 67. The direct [Lean proof](complete/Low.lean) covers all matrices and offsets in dimensions three and four. Its only small grid enumeration counts nonzero triples of a given sum.

**When does equality hold in dimension four?** The final corollary in Appendix D proves that separate permutations of rows and columns give two invertible two-by-two diagonal blocks with no zero entries within either block. The output target must equal $Aa$. Conversely these conditions suffice. [The exhaustive calculation](verification/check_four.py) tested both implications for every representative and every normalized offset, with multiplicities totaling 663,552 matrices and 414,720,000 matrix–offset triples at equality. [Further tests](verification/check_elementary.py) include the two-coordinate saving and the incidence inequality. The classification and the exclusion of counts 65 through 71 have written proofs.

**What changes after a deletion?** [Appendix E](graded.pdf#page=28) characterizes the equality cases in dimensions two, four, six and eight, gives the second ordinary count and determines the distribution of ordinary counts among the minimizers after deletion. A separate review checked that an extremizing plane in a quotient lifts to a plane of the original labels. Concurrence holds for every first assignment. Affine spanning then forces the same rank before lifting. For fixed $a$ and $n=2m$, there are $C_m=((2m)!)^2 192^m/(4^m m!)$ ordinary minimizing matrices. There are $n C_m5^{n-2}$ minimizing pairs $(A,H)$ after deletion. The count of matrices admitting some such hyperplane is $C_m(1+n(5^{n-2}-1))$. In all cases $b=Aa$.

For four coordinates we checked **every affine hyperplane** after normalizing matrices and targets. There are 780 hyperplanes for each of 5,893,780 cases. A hyperplane containing fewer than $|U|-36$ points of the entire input grid cannot give a count of 36 or less. This rules out 4,533,768,960 cases. Direct intersection handles the other 63,379,440. For fixed $a$ the reconstructed totals at 32 are 64,364,544 matrices and 66,355,200 matrix–hyperplane pairs, each with $b=Aa$. Among those pairs, 2,654,208 start with 64 witnesses, 42,467,328 with 72 and 21,233,664 with 76. [Independent block counts](verification/check_shapes.py) agree. Allowing $b$ to vary, exactly 2,123,366,400 triples $(A,b,H)$ give 36. The [gap checks](verification/check_gap.py) convert labelled examples to invertible matrices and recount the witnesses. All 286,900 pairs of distinct noncoordinate directions with offsets on the four-dimensional input grid leave at most 176 points, with equality in 480 cases. This is a bound for the selected constraints in that argument. We do not assert attainment of 176 under all eleven tests.

**Odd dimensions.** [Appendix F](graded.pdf#page=33) gives three types of ordinary minimizing matrix. [An exhaustive test in dimension three](verification/check_odd.py) used 112 representatives, all 125 adjusted output targets and 155 affine planes, covering 1,488,000 invertible matrices after undoing the normalizations. A second implementation used all 3,875 unordered independent projective row triples. Both obtained 135,936 matrices for some targets, 156,672 ordinary minimizing pairs $(A,b)$ and 552,960 minimizing triples $(A,b,H)$ for fixed $a$. The possible counts before a minimizing deletion are 24, 25 and 28. Higher-dimensional totals are deduced from the proved classification. Direct counts on specific higher-dimensional examples test those deductions.

**Gaps.** [Appendix G](graded.pdf#page=39) proves the next count after deletion. If a five-label plane occurs, first translate its common forbidden point to the origin at equality. Each remaining target varies affinely on a punctured line. When no plane occurs, equality in a quotient would force such a plane to lift if its five equations were concurrent for every first assignment. Otherwise at least half the minimizing first assignments fail concurrence, by the earlier lower bound for a deletion. Separate reviews checked the induction order and the strict branches. [The branch checks](verification/check_second.py) recount both next values on actual invertible matrices with translated forbidden vectors in dimensions one through eight.

The [29 exact computations](verification/) use the Python standard library. They include finite examples over the actual fields and deliberate failure cases at endpoints. [NumberChecks.lean](complete/NumberChecks.lean) verifies the table arithmetic, the joint numerical inequalities and the signed corrections. [OddNumbers.lean](complete/OddNumbers.lean) checks the further character bound for eleven labels in rank five and the two distributions on triples. [Blocks.lean](complete/Blocks.lean) and [Next.lean](complete/Next.lean) witness every entry in Table 1. [Sharp.lean](complete/Sharp.lean) verifies the universal lower bounds for both minima through dimension four. The character method itself, higher-dimensional lower bounds, classifications and gap arguments have written proofs. The Lean list theorem is over the five-element field. The written algebraic theorem covers arbitrary fields of characteristic five.

### Verification scope and credit

Fresh internal reviews examined the foundations, interpolation and final lift of Wang–Yang separately, the two-basis argument of Jafari, the overlap with Gebendorfer, the extension to arbitrary characteristic-five fields, the temporary-copy argument and duality, the alternative proofs, both equality classifications, the second ordinary counts and the integrated manuscript. The [replay guide](verification/) identifies the exact scope of the independent programs and Lean files. The programs check actual witnesses as well as identities. An early independent signed-sum test omitted a factor $(-1)^n$ from the negative matrix columns. The odd-dimensional test caught it. The corrected checker agrees through the largest sampled order, 101. The source paper's sign was correct.

Nazeeh Abdul-Hadi initiated and directed the investigation. He specified the order-fifteen starting point, the rank-11/12 reduction, the question about additional forms and the independent and formal checks. Wang and Yang cite his structural result, the seven-element theorem and the manuscripts through dimensions 25, 26 and 27 in references 1–5 of their first version. Credit for settling the remaining field belongs to Wang and Yang. OpenAI Codex developed the arguments in this revision, drafted the manuscript, wrote the tests and the local Lean extensions, and performed the separate internal reviews. The public Lean proof remains credited to yhay81. The separate reviews are internal checks. No external referee report is claimed.

---

## Historical verification records

The entries below preserve the status at the indicated dates. Statements about unresolved dimensions in these records predate the 27 December resolution.

[Dividing products and nowhere-zero vectors in dimension twenty-seven](division.pdf) by Nazeeh Abdul-Hadi · [LaTeX](division.tex) · [Source and checks](division-arxiv.zip) · [Lean bounds](division/Bounds.lean) · [Coordinate cancellation](division/Coordinate.lean) · [Affine lines](division/Fibres.lean)

## Affine avoidance through order 27

For an invertible matrix A over F₅ of order at most 27 and arbitrary a and b, some x has all coordinates of x−a and Ax−b nonzero. The original assertion takes a = b = 0. The proof uses the [order-26 theorem](columns.pdf), [one extra form through rank 22](joining.pdf) and the [fixed-order affine equivalence](pivots/Transfer.lean). As of 26 December, this left order 28 over F₅ as the next case.

### Reproduction and independent audit

The [source archive](division-arxiv.zip) contains the paper and 18 ancillary files. The 43-page PDF was built with three passes of pdfLaTeX from the extracted archive with shell escape disabled. Every rendered page was inspected. The [driver](division/replay.py) checks all 69 expected rows from ten computations. The first run checked the rows and then lacked permission to remove an empty temporary directory. A clean replay of the installed files reproduced all 69 rows and exited successfully. The comparison rejected 383 altered or truncated outputs. Thirteen bounded Codex reviews used frozen inputs. They are internal checks and do not establish priority or constitute external peer review.

* The [projection search](division/profiles.py) retains 47,038 integer profiles. An independent enumeration reproduced every cell. The final review also tested the fixed-order affine transformation on all 300,000 combinations of a matrix and both offsets in order two. The [matrix tests](division/matrix.py) cover all 480 invertible order-two matrices with 25 translated targets each and 32 order-27 matrices in the original and affine formulations. They detect a ternary obstruction and altered exclusions.
* At five checks, an independent calculation with direct polynomial multiplication confirmed the 59,634 [pairing tests](division/triples.cpp) and all 180 cubic exclusions. A second enumeration using arbitrary bases reproduced the 4,383 classes in the [ten-column computation](division/doubles.cpp), including one without a frame.
* At eleven checks two triples can both be discarded at fifteen units. The fourth support bound forces any fourteen original units to span the eleven checks. An independent implementation of the [shift calculation](division/polarize.cpp) resolved every visit, including five fourteen-unit lists that passed the lower-degree tests. A separate count using all 372,000 projectivities confirmed the orbit counts.
* At eight checks, independent arithmetic reproduced all 148 [multiplication](division/multiply.cpp) and [extension](division/extend.cpp) ranks. The [division tests](division/relations.cpp) explicitly include both projective classes of the 2211 pencil. The [six-double calculation](division/sixline.cpp) has six exceptional zero products. In each, every five of the six double columns have rank three, forcing a pencil of weight at most ten where twelve is required. The fourteen-position exchange assertion has a geometric proof and an [enumeration of 105,387 classes](division/exchange.cpp).

### Formal scope

Lean 4.19.0 checked 17 declarations in [Bounds](division/Bounds.lean), [Coordinate](division/Coordinate.lean) and [Fibres](division/Fibres.lean) using only the standard distribution. They cover numerical consequences of the projection and rank bounds, multiplication and cancellation in the truncated coefficient representation, and an affine triangle argument. The geometric reductions, applications of those lemmas and exhaustive searches remain outside Lean. The [theorem for all eligible fields other than five](formal/Sharp/Field.lean) has its own [replay record](formal/replay.txt).

### Status and contributions

The December 26 search included the [public errata thread](https://github.com/BoundlessResearch/OpenProblems/issues/1151), [Jafari](https://hexagonmath.org/2612.04439), [Wu and Peng](https://doi.org/10.5281/zenodo.25404076), [Gebendorfer’s research programme](https://jonasgebendorfer.org/research) and the other papers, threads and repositories discussed below. That search predated Wang and Yang's 27 December proof and found no earlier proof through order 27.

Nazeeh Abdul-Hadi initiated and directed the project, specified the dimension-15 and rank-11/12 starting point, and requested independent and formal checks. OpenAI Codex developed the mathematical arguments, manuscript, programs and formal checks. The separate reviews also contributed the geometric exchange argument.

[Joining annihilator tests and nowhere-zero vectors over the five-element field](joining.pdf) by Nazeeh Abdul-Hadi · [LaTeX](joining.tex) · [Source and checks](joining-arxiv.zip) · [Lean row argument](joining/Rows.lean) · [Lean bounds](joining/Counts.lean)

## One extra form through rank 22

For any invertible matrix over F₅ of order at most 22, its nowhere-zero witnesses span the whole input space. This is the [second formulation](polar/Witness.lean) of the homogeneous extra-form property. More generally, a list of nonzero forms of rank at most 22 is avoidable if each subspace of dimension r contains at most 2r+1 labels. At length 27 and rank 12 or length 36 and rank 17 the [new theorem](joining.pdf) requires at most 2r labels in every proper subspace. The ordinary [affine matrix result](columns.pdf) reaches dimension 26.

### Reproduction and independent audit

The [source archive](joining-arxiv.zip) includes the [driver](joining/replay.py) and [replay instructions](joining/). The PDF was built by three passes of pdfLaTeX with shell escape disabled from the extracted archive and inspected in rendered form. Separate bounded Codex reviews used pinned inputs and independent implementations. They are internal checks. The finite computations establish the enumerated assertions once the coverage arguments in the manuscript are applied.

* Rank 12 uses a [search on 144,358 plane configurations](joining/planes.cpp). An independent checker extended support orbits, fixed three shift coordinates and omitted the determinant shortcut. Both searches found zero survivors. A separate basis-exchange calculation multiplied by the full list in the original ring and reproduced the [four multiplication rows](joining/products.cpp). The degree-five argument retains the common direction between two six-spaces. Only the degree-four result is used after projecting away that direction. Review corrected the singleton-pivot argument. A paid deletion on a repeated point could otherwise pay for more than one label.
* Rank 17 uses restrictions of cohomology classes to seven points. Direct multiplication in the truncated polynomial ring agreed with [the three-check calculation](joining/choices.cpp) on 30,928 visits. It is necessary to search for a successful triple. In 48 of the 1,232 visits of type 2223333 there was just one successful choice.
* Rank 22 uses [7,597 numerical profiles](joining/profiles.py), [37,320 height tests](joining/heights.cpp) and [1,248 checks on six positions](joining/fibres.py). The initial seven direction patterns omitted one projective class of type 2211. The two classes have singleton slope ratios 2 up to inversion, or 4. The revised calculation checks both. A second calculation used all 336 multiplicity assignments and 15,625 linear forms. Review also identified a six-direction obstruction that can arise when merging a triple and a pair. The proof handles it by changing the merger once the slack bound forces a two-dimensional intersection.
* The [matrix tests](joining/examples.py) check every invertible matrix of order two and all 24 nonzero extra forms at five, the ternary negative control, and eight witness bases per order at 12, 15, 17 and 22. These are regression tests.

### Formal scope

Lean 4.19.0 verified 16 declarations in [Counts.lean](joining/Counts.lean) and [Rows.lean](joining/Rows.lean), with dependencies contained in the standard Lean axioms. These establish arithmetic implications for the projection and rank bounds and the length-nine contradiction from the row and coefficient conditions. The derivation of the conditions, the exhaustive tables, the general geometry and the full assertion at five remain outside Lean.

### Status and contributions

The December 26 checks of [graded injectivity](https://hexagonmath.org/2612.04439), public threads and repositories discussed in the order-26 record below revealed no prior resolution at five or earlier proof of these bounds. No priority or external peer review is claimed.

Nazeeh Abdul-Hadi initiated and directed the project, specified the dimension-15 and rank-11/12 starting point and requested the independent audits and formal verification. OpenAI Codex developed the mathematics, manuscript, code and formal checks.

[Combining columns and nowhere-zero vectors in dimension twenty-six](columns.pdf) by Nazeeh Abdul-Hadi · [LaTeX](columns.tex) · [Source and checks](columns-arxiv.zip) · [Lean substitution proof](columns/Combine.lean) · [Coefficient identities](columns/Lower.lean) · [Bounds](columns/Bounds.lean)

## Affine avoidance through order 26

For all invertible matrices over F₅ of order at most 26, each input and each output position can avoid a prescribed field element. Setting all forbidden elements to zero gives the original assertion. The [paper](columns.pdf) uses the [fixed-order equivalence](pivots/Transfer.lean), [order 25](cubic.pdf) and the [extra-form theorem through rank 21](polar.pdf).

### Reproduction and independent audit

The [archive](columns-arxiv.zip) contains the paper source and [ancillary files](columns/). Three passes of pdfLaTeX with shell escape disabled produced the 29-page PDF from the extracted package. Seven bounded internal reviews used separate Codex sessions with pinned inputs. They covered different parts of the proof. There is no assertion of external peer review.

* The [driver](columns/replay.py) regenerated 22,552 candidate profiles and checked every row of six numerical tables. It rejected 99 altered or truncated outputs. The [matrix tests](columns/matrix.py) covered all 480 invertible matrices of order two with 25 translated offsets each, detected the ternary obstruction and tested 32 matrices of order 26 with both homogeneous and affine exclusions. These tests check the interpretation of the result.
* The seven-check tests include 505 plane classes and 4,382 three-space classes. Independent multinomial calculations gave the same ranks. The [height search](columns/heights.cpp) covered 63,360 configurations. Review clarified that substitution is injective on polynomials with coefficients in the original field. At ten checks the proof now handles the case of zero relations separately, since two triples can give surplus two before homogenization.
* The [eleven-unit test](columns/eleven.cpp) checks rank on the original positions. In the row retaining all eleven, the 1,037 spaces passing the polynomial tests all violate the required subset rank. Independent enumeration of the projective supports and a separate implementation of the polynomial and line conditions confirmed the exclusions. At twelve units the individual quadratic ranks depend on the choice of coordinates. The supplied representatives give 1,456 then 1,037 visits after the rank and point tests. A different choice exposed a discrepancy in draft intermediate counts. The [simultaneous test](columns/lines.cpp) rejects all cases at twelve and thirteen units.

### Formal scope

Lean 4.19.0 checked 15 declarations in three files. [Combine.lean](columns/Combine.lean) proves the retraction and injectivity of the indeterminate substitution, its effect on the equations and preservation of forbidden-ideal membership. [Lower.lean](columns/Lower.lean) proves two coefficient identities and [Bounds.lean](columns/Bounds.lean) checks numerical implications. The reported dependencies are contained in the standard three axioms. The projective size calculation has no axiom dependencies. The complete argument over F₅, in particular the geometric reductions and exhaustive calculations here, remains outside Lean.

### Status and contributions

The December 26 literature and repository checks included [Jafari](https://hexagonmath.org/2612.04439), [Wu and Peng](https://doi.org/10.5281/zenodo.25404076), [the public errata discussion](https://github.com/BoundlessResearch/OpenProblems/issues/1151), [the group-ring question](https://github.com/the-omega-institute/trureturing/issues/14273), [MathOverflow](https://mathoverflow.net/questions/311958/a-nowhere-zero-point-in-a-linear-mapping-conjecture), [the aiXiv tracker](https://aixiv.online/problems/alon-jaeger-tarsi-conjecture) and [the formal statement](https://github.com/google-deepmind/formal-conjectures/commit/25a24031ff6bea625311c85585e4a2b77025a098). No verified unrestricted result at five or prior proof through dimension 26 was found. Search cannot certify priority.

Nazeeh Abdul-Hadi initiated and directed the project, specified the dimension-15 starting point and the one-extra-form reduction to ranks 11 and 12, and requested independent audit and formal verification. OpenAI Codex developed the arguments, manuscript, programs and formal proofs.

[Polar forms and one extra linear form in the Alon–Jaeger–Tarsi problem](polar.pdf) by Nazeeh Abdul-Hadi · [LaTeX](polar.tex) · [Source and checks](polar-arxiv.zip) · [Lean branching proof](polar/Branch.lean) · [Lean spanning criterion](polar/Witness.lean) · [Lean bounds](polar/Numbers.lean)

## One extra form through rank 21

For every invertible matrix `A` over F₅ of order at most 21, the vectors `x` for which `x` and `Ax` are nowhere zero span the whole space. Equivalently, for each prescribed nonzero linear form `b` there exists such an `x` with `bx ≠ 0`. The [paper](polar.pdf) proves the stronger list assertion under the bound of `2r+1` labels in every subspace of dimension `r`. Its other two results apply to 25 labels of rank 11 or 34 of rank 16 with at most `2r` in each **proper** subspace. These strengthen [the previous rank bounds](critical.pdf). Without the extra form, the [affine theorem](cubic.pdf) reaches order 25.

### Reproduction and independent audit

The [archive](polar-arxiv.zip) contains the paper source and [replay instructions](polar/). Three passes of pdfLaTeX with shell escape disabled built the 37-page paper from an extraction. The rendered pages were inspected. Eleven bounded internal reviews used fresh Codex sessions with separate pinned inputs. These were project checks, not outside peer review.

* The [four-variable search](polar/four.cpp) made 26,515,737 prefix visits. The five rows agree with a separate calculation by truncated multiplication. The rank bound is six in every row with a zero product.
* The [plane enumeration](polar/shapes.h) gives 611, 79,224 and 26,760 representatives at lengths 13, 14 and 15. Independent checks used binary-cubic interpolation and orbit counting. The [polar search](polar/plane.cpp) ended with zero deferred cases at lengths 13 and 14 and in both codimensions at length 15. An independent solver covered all shorter representatives and one word in each of the 134 length-15 support orbits in both codimensions. The full length-15 search used the supplied algorithm.
* The short lengths exposed a real obstruction to a weaker argument. Review corrected an early cutoff that dropped terms with too many zero evaluations for the leading test but few enough for a later test. Even with correct coefficients, the polynomial conditions alone admit spaces on 2 and 698 shapes at lengths 13 and 14. Polarizing at vectors known to lie in the shift space forces relations in the **original** relation space. Each nonzero such relation must have weight at least five. This additional condition eliminates all 700 cases. The [length-14 example](polar/examples.py) computes a forced row of weight three.
* Two implementations of the [quadrangle search](polar/groups.cpp) agreed on all 38 rows. Of the 119, 2,261 and 9,434 records in the three cases, no compatible triple survived. Review caught and corrected eight transcribed entries in the Python replay table. The [three-check calculation](polar/three.cpp) has 56,992 direct successes and 80 cases with five triples on a line. A second calculation used determinants and direct polynomial multiplication. The [driver](polar/replay.py) builds all four programs and verifies the tables and deferred counts. In testing it rejected 62 altered or incomplete outputs.
* [Direct tests](polar/examples.py) covered all 480 invertible matrices of order two at five with all 24 nonzero rows, detected a failure at three and found witness bases on eight fixed-seed matrices at each of orders 11, 15, 16 and 21. These examples check the interpretation of the proof.

### Formal scope

Lean 4.19.0 checked 17 declarations in the three files. [Branch.lean](polar/Branch.lean) proves the product rank bound, the estimate on the radical of a symmetric form and the intersection rule for the search. [Witness.lean](polar/Witness.lean) proves the spanning equivalence for the given matrix. [Numbers.lean](polar/Numbers.lean) verifies numerical implications, including the pencil and four-list checks with no axioms. All other printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. There is no unproved problem-specific axiom. The geometry, independent-face cohomology and exhaustive programs remain outside Lean. The [all-dimensional theorem for fields other than five](formal/Sharp/Field.lean) is separate.

### Status and contributions

The December 26 search included [Jafari's graded injectivity paper](https://hexagonmath.org/2612.04439), [Wu and Peng's independent-face argument](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), [MathOverflow](https://mathoverflow.net/questions/311958/a-nowhere-zero-point-in-a-linear-mapping-conjecture), [the public errata thread](https://github.com/BoundlessResearch/OpenProblems/issues/1151), [the formal statement](https://github.com/google-deepmind/formal-conjectures/commit/25a24031ff6bea625311c85585e4a2b77025a098), public proof discussions, papers and repository histories. It found further work on primes at least seven and no verified unrestricted proof at five or prior proof of the three stated improvements. This search cannot establish priority.

Nazeeh Abdul-Hadi initiated and directed the investigation, specified the dimension-15 starting point and the one-extra-form reduction to ranks 11 and 12, and requested independent audit and formal verification. OpenAI Codex developed the mathematical arguments, code, formal checks and manuscript.

[Cubic conditions and nowhere-zero vectors in dimension twenty-five](cubic.pdf) by Nazeeh Abdul-Hadi · [LaTeX](cubic.tex) · [Source and checks](cubic-arxiv.zip) · [Lean certificates](cubic/Verify.lean) · [Derivative equations](cubic/Equations.lean) · [Excess bound](cubic/Excess.lean)

## Affine avoidance through dimension 25

The [paper](cubic.pdf) proves that for every invertible matrix `A` over F₅ of order at most 25 and any two prescribed vectors `a,b` there exists `x` with `x−a` and `Ax−b` nowhere zero. Taking zero offsets recovers the original problem in these dimensions. The result uses [order 24](incidence.pdf) and [one extra form through rank 20](critical.pdf). The first remaining order here is 26. The separate [all-dimensional formal result](formal/Sharp/Field.lean) covers every other eligible field.

### What is checked

The [source archive](cubic-arxiv.zip) includes the LaTeX and [reproduction instructions](cubic/). A fresh extraction built the 25-page paper in three pdfLaTeX passes with shell escape disabled. The pages were inspected after rendering.

* [Projection candidates](cubic/profiles.py) number 9,582 under the numerical projection and prefix tests. These tests allow unrealizable profiles. [Three checks](cubic/three.cpp) cover 61,160 configurations, of which 784 pass directly and 60,376 after identifying three labels within one group.
* The [rank-four calculations](cubic/small.cpp) check 9,360 configurations on seven columns, 175,976 on eight and 5,204 frame orbits on nine. For the [conditional counts](cubic/eight.cpp), all 75,980,800 fibres are nonempty, with largest fraction 112/468, strictly below one quarter.
* The [nine-unit calculation](cubic/cubics.cpp) counts the possible shifts simultaneously. The two nine-unit searches test 11,812 and 29,465 projective points after the linear conditions and rank cutoff. In the basis case four planes survive, all giving three relations supported on six units. In the collinear case none of the 28 sets with 31 points spans a plane. The [ten-unit calculation](cubic/ten.cpp) gives 1,108 planes and 328 satisfying the subset rank bound. The required pair of vanishing coefficients fails in every case.
* The [integer checker](cubic/check.py) verifies lower bounds of 8, 10, 1,053, 271 and 116 solutions under the five respective sets of hypotheses. Fifteen corruptions involving the claimed numerator, sign or type domain were rejected. The [matrix tests](cubic/matrix.py) verified witnesses on 480 invertible matrices of order two with 12,000 translated affine cases, and on 16 matrices of order 25 for both zero and nonzero offsets. They detected the known failure over F₃. Sampled matrices only test the transfer.
* In Lean 4.19.0 the [five numerators and their inequalities](cubic/Verify.lean) use no axioms. [Equations.lean](cubic/Equations.lean) checks the five-vertex identity and coefficient equations in characteristic five. [Excess.lean](cubic/Excess.lean) proves the minimal-excess argument for finite coefficient tables under the stated directional hypotheses. Their dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The geometric reductions, direction hypotheses, projective searches and the interpretation of the packed transform remain outside Lean. No end-to-end Lean proof at five is claimed.

### Independent audit

Six internal reviews used separate fresh Codex sessions and pinned inputs. The checks included an alternative partition and determinant enumeration, direct multiplication in the truncated ring, exact Fourier fibre counts and a separate evaluation of all 3,037 permitted transform residuals. A second census used Burnside's lemma on 233,259,900 multisets before symmetry reduction in the nine-unit case. The 27 coefficient equations were replayed on all 15,625 shifts in each surviving plane's six-dimensional space. Review corrected a table count and a prototype that normalized projective points by the first free coordinate before using a test that expected the first nonzero coordinate. The final ten-unit counts above use the latter normalization and test every subset size.

### Literature and contributions

The proof uses the [weighted projection lemma of Wu and Peng](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex) and the [affine transfer of the SII MathRSI team](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/paper.tex). The December 20–21 search of papers, [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), [MathOverflow](https://mathoverflow.net/questions/311958/a-nowhere-zero-point-in-a-linear-mapping-conjecture), [public proof discussions](https://github.com/1337isnot1337/solved-conjectures/issues/303), GitHub repositories and recent commits found no verified unrestricted proof at five or matching order-25 theorem. This bounded search does not establish priority.

Nazeeh Abdul-Hadi initiated and directed the investigation, specified the dimension-15 starting point and requested independent verification. OpenAI Codex developed the new mathematical arguments, manuscript, code and formal checks.

[Exterior contraction and one extra form in the Alon–Jaeger–Tarsi problem](critical.pdf) by Nazeeh Abdul-Hadi · [LaTeX](critical.tex) · [Source and checks](critical-arxiv.zip) · [Lean incidence bounds](critical/Blocks.lean) · [Lean arithmetic](critical/Arithmetic.lean)

## Homogeneous avoidance with one extra form through rank 20

The [proof](critical.pdf) treats nonzero linear forms over F₅. A common nonzero evaluation exists under each of three sets of conditions.

* For 23 labels in rank 10, each proper subspace of dimension `r` contains at most `2r` labels.
* For 32 labels in rank 15 the same proper-subspace hypothesis holds.
* In rank at most 20, every subspace of dimension `r`, including the whole span, contains at most `2r+1` labels.

The third statement applies in particular to the input and output forms of an invertible matrix together with any one nonzero linear form. The proof uses the affine order-24 theorem below. The later cubic argument above treats matrix order 25.

### Reproduction

The [source archive](critical-arxiv.zip) includes the LaTeX and [replay instructions](critical/). Three pdfLaTeX passes on a fresh extraction, with shell escape disabled, produced the 34-page PDF. The renderings were inspected, including the revised pages.

* The [quadratic extension test](critical/planes.cpp) uses exact elimination modulo five. Of 717 initial rank-four frame orbits, 51 pass the cochain test. No length-15 branch reaches a leaf. The two length-16 branches give 14 visits, allowing repetitions. For all 14 the incidence bound is at most 42, while a realization on the preceding list would require at least 48.
* The [coefficient calculation](critical/fourteen.py) tests 2,400 configurations surviving the line bound. In the last 96, all six coefficients on distinct doubles are nonzero. Translation invariance gives a relation on their original lifts. The [profile calculation](critical/profiles.py) covers 9, 24 and 1,258 proper projection profiles in ranks 10, 15 and 20 respectively. Fourteen of the 16 normalized five-list sums have size 25 and the other two have size 23.
* The [instance tests](critical/instances.py) certify two disjoint bases in all 1,771, 496 and 41 sublists of size twice the rank for the three examples, then check every coordinate and extra form. The all-input conclusion uses the mathematical argument.
* [Arithmetic.lean](critical/Arithmetic.lean) checks rank and multiplicity bounds and all 16 final sumset sizes. [Blocks.lean](critical/Blocks.lean) proves the incidence inequalities for two families of sets under explicit intersection and colour conditions. Their printed dependencies in Lean 4.19.0 are contained in `propext`, `Classical.choice` and `Quot.sound`. Neither uses `sorry`, native decision or a problem-specific axiom. The cohomology, geometric reductions, rank-four enumeration and complete quinary theorems remain outside Lean.

### Audit and sources

Seven bounded internal reviews used fresh Codex sessions with pinned inputs. They checked the exterior map, restriction and deletion arguments, transfer of earlier rank bounds, weight-eight mergers, cohomological alternatives, and how the existing integer certificates apply. In particular they checked a second implementation of the rank-four search using interpolation and a different frame rule. It obtained the same 11 weighted orbits. Direct cochain calculations on all 11,476 six-point sets containing a fixed basis found 48 with nonzero classes invisible on the five-point restrictions. All 48 consisted of two complementary triangles. Each of the 6,912 ways to adjoin an off-line point removed that exception. Further checks included 59,724 ordered coefficient completions, the earlier nine-column calculation, and all 15,625 assignments of six affine lines in distinct directions.

The proof builds on [Wu and Peng](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex) and the earlier [residue](residues.pdf) and [incidence](incidence.pdf) proofs. The 20 December checks of [aiXiv](https://aixiv.online/problems/alon-jaeger-tarsi-conjecture), papers, [public discussion](https://mathoverflow.net/questions/311958/a-nowhere-zero-point-in-a-linear-mapping-conjecture), GitHub repositories, issues and recent commits did not locate an unrestricted resolution at five or a matching extra-form result. This is a bounded search, with no priority claim.

Nazeeh Abdul-Hadi directed the investigation, selected the dimension-15 starting point and required independent verification. OpenAI Codex developed the new proofs, code, formal checks and manuscript.

[Incidences of short equations and nowhere-zero vectors in dimension twenty-four](incidence.pdf) by Nazeeh Abdul-Hadi · [LaTeX](incidence.tex) · [Source and checks](incidence-arxiv.zip) · [Lean certificates](incidence/Verify.lean) · [Trace bound](incidence/TraceBound.lean)

## Affine avoidance through dimension 24

For each invertible matrix of order at most 24 over F₅ and each pair of prescribed vectors `a,b`, some `x` avoids `a` on the input and `b` on the output, coordinate by coordinate. Taking both vectors zero gives the original assertion. The proof uses [order 23](pivots.pdf), [one extra form through rank 19](residues.pdf) and [Wu and Peng’s independent-face argument](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex). The next matrix order to test over F₅ is 25.

### Reproduction and scope

The [source archive](incidence-arxiv.zip) contains the standalone LaTeX and [ancillary checks](incidence/). Three pdfLaTeX passes with shell escape disabled produced the 20-page PDF. All pages were inspected.

* [Projection calculation](incidence/directions.py) counts 3,911 possible profiles for the four remaining values of `q`. These include all actual group counts and weight totals allowed by the bounds. Of 64 step choices for six directions, 24 give a sumset of size 22 and 40 cover all 25 points.
* [Integer replay](incidence/check.py) verifies six certificates without an optimizer. The five-check systems give at least 33, 2, 24 and 23 solutions under their minimum row support hypotheses. If that hypothesis fails, the proof keeps the values at discarded positions free to solve the remaining scalar equation. The eight-check estimates of 93 and 345 apply to the right sides chosen by the proof. They count solutions of normalized systems, with no implication that arbitrary targets meet the same bounds.
* [Matrix tests](incidence/matrix.py) check both homogeneous and affine witnesses directly in 16 deterministic order-24 examples and solve 12,000 translated order-two systems. They also detect the failure over F₃. The cases are tests of the formulation and the rank-one transfer, separate from the proof over all inputs.
* [Lean 4.19.0 with Std](incidence/Verify.lean) uses [integer polynomial evaluation](incidence/Transform.lean) to recompute the six residual bounds. The six equalities and the final inequalities print no axiom dependencies. The data [emitter](incidence/emit.py) reproduces the signed inputs byte for byte. [TraceBound.lean](incidence/TraceBound.lean) proves the general trace identity and the positive-margin implication for finite lists with a syndrome, using [TraceShell](lean/TraceShell.lean). Its dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, native decision or problem-specific axiom in these proofs. The identification of the packed arithmetic with the character sums, the incidence and projection arguments and the application of the bounds to all quinary matrices are written proofs. The [fixed-order affine equivalence](pivots/Acceptance.lean) is proved separately.
* A separate rebuild checked all 70 entries of the [formal replay plan](formal/replay.py) on Lean 4.19.0 with mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [original and affine matrix theorems outside F₅](formal/Sharp/Field.lean) use only the three standard axioms listed above.

### Audit and sources

Five bounded internal reviews used fresh Codex sessions with pinned inputs. They checked the transfer of rank ranges, 2,421 single-circuit counting profiles, the last pivot alternatives, the small-support reductions and attainable targets, and the incidence and arithmetic arguments. In the slack-four reduction, homogenization may reach rank 20. The rank-19 input is needed only on a proper subspace in that branch. When projecting to a plane we explicitly omit the possible triple. In the seven-unit system there are at most two pure triples, so the target expectation is already at most 2/3.

The independent replays compared all 533,425 entries of the four smaller transforms, all 2,097,124 entries of the two larger transforms and the 48,196 upper-bound entries in the latter two. Another calculation checked the integer digit extraction for all 3,473 source types. The largest absolute coefficient required 107 bits against the proven bound of 120. Normalization agreed with direct counts on 62,500 translated list and target tests of a two-row system. The archive verifier rejected eight control files with invalid signs, changed numerators, deleted multipliers or unsupported rank bounds. These reviews take earlier results as inputs in their stated ranges and are internal checks.

The 20 December follow-up covered the [problem tracker](https://aixiv.online/problems/alon-jaeger-tarsi-conjecture), [Wu and Peng](https://aixiv.online/abs/2612.07124), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), [SII MathRSI](https://github.com/lisresearchgroup/math-rsi/tree/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt), [Oli Research](https://github.com/skishore23/Oli-Research/tree/a9eeee107f576bb1c7bf2a5b3645434fc51fd72e/studies/alon-jaeger-tarsi-uniform), [the public support discussion](https://github.com/1337isnot1337/solved-conjectures/issues/303), [a group-ring investigation](https://github.com/the-omega-institute/trureturing/issues/14273) and further paper, repository and issue searches. It located no verified unrestricted solution at five, counterexample or earlier matching order-24 result. This search is incomplete and no priority claim is made.

Nazeeh Abdul-Hadi directed the investigation, specified the dimension-15 reductions and requested independent and formal checks. OpenAI Codex developed the new arguments, calculations, Lean files and manuscript.

[Residues on triangles and quartic forms in the Alon–Jaeger–Tarsi problem](residues.pdf) by Nazeeh Abdul-Hadi · [LaTeX](residues.tex) · [Source and checks](residues-arxiv.zip) · [Lean arithmetic](residues/Arithmetic.lean)

## One extra homogeneous form through rank 19

The [proof](residues.pdf) works with nonzero labels spanning a space over F₅. It establishes the following three statements.

* At rank 9 and length 21, a functional nonzero on every label exists if each proper subspace of dimension `j` contains at most `2j` labels.
* The same holds at rank 14 and length 30.
* At rank at most 19, allowing `2j+1` labels on every subspace of dimension `j`, including the entire span, still permits a witness. Equivalently the labels can be partitioned into two independent lists and at most one additional label.

The last result applies in particular to the coordinate forms, rows of an invertible matrix and one further nonzero homogeneous linear form. It is an input to the order-24 proof above. The earlier paper treats every other eligible field in arbitrary dimension.

### Reproduction

Use the [clean source archive](residues-arxiv.zip) and [replay instructions](residues/). Three pdfLaTeX passes without shell escape produced the 27-page paper. All pages were inspected. The checks use the following data.

* [The rank-nine verifier](residues/support.py) and [multipliers](residues/rainbow.json) count field-value histograms on the eight active positions, allowing translations on evaluations. An independent enumeration of all 390,625 eight-letter words for each of thirty representatives reproduced both residuals and the three positive bounds.
* [The grid check](residues/grid.py) returns coefficients 3, 0, 1. The first identification controls the rank of the lifted relations. Two identifications on positions in different rows and columns then yield a nonzero coefficient. The optional sumset computation covers all 3,125 targets in all 128 list patterns.
* [The nine-column test](residues/nine.cpp) excludes the 732 exceptional ninth points of the preceding paper. A separate computation with truncated polynomials confirmed the complete count. [The degree-four kernel](residues/core.cpp) has dimension nine on all 74 normalized cases. An independent computation from nullspaces reproduced the ranks 1, 6, 21, 56 and 117 for multiplication in degrees zero through four. [The quartic check](residues/quartic.py) expands both sides on all 8,855 degree-four monomials in twenty variables.
* [The instance tests](residues/instances.py) exhibit partitions into two bases for all 1,330 and 435 sublists in the two examples. Each test evaluates the proposed witness directly on the original matrix and the extra forms. These instances are sanity checks. The proof covers every admissible list.
* [Lean 4.19.0 with Std](residues/Arithmetic.lean) checks the final scalar certificate deductions, the rank-14 parameter inequalities, the three sums on the array, the tensor rank table and the last numerical contradiction. The printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The geometry, cohomology, finite searches and deduction of the avoidance theorem remain outside Lean. There is no use of `sorry` or a problem-specific axiom in the new file.

### Independent checks and provenance

Six bounded reviews used fresh Codex sessions reading pinned local packets. One found incorrect merger counts and a genuine gap for intersecting lines in rank five. The corrected argument treats both skew lines and a concurrent configuration. Another review verified all 6,944 normalized skew fillings and all 81 ordered coefficient pairs. A third finding concerned the actual number of directions in the rank-19 seven-check case. The proof now eliminates the smaller counts by projection to a plane. The last two reviews covered the annihilator induction and the quartic identity with its component count. These are independent internal checks, with earlier results assumed in their stated ranges.

The proof builds on the preceding papers and [Wu and Peng’s resolution on independent faces](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex). The 20 December search included [their indexed paper](https://aixiv.online/abs/2612.07124), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), the public proof discussions, repository and preprint searches recorded below. It located no verified unrestricted proof at five, counterexample or matching rank-19 extra-form result. This is a bounded search. No priority claim is made.

Nazeeh Abdul-Hadi directed the project, specified the starting dimension-15 reductions and required independent and formal checks. OpenAI Codex developed the new arguments, programs and manuscript.

[Pivots, parity checks and nowhere-zero vectors over the five-element field](pivots.pdf) by Nazeeh Abdul-Hadi · [LaTeX](pivots.tex) · [Source and checks](pivots-arxiv.zip) · [Lean arithmetic](pivots/Profiles.lean) · [Lean affine equivalence](pivots/Acceptance.lean)

## The five-element field through dimension 23

[The paper](pivots.pdf) proves the affine statement for every invertible matrix of order at most 23 over F₅. It also proves homogeneous avoidance with one extra form through rank 18. It builds on [order 22](fibres.pdf), [the earlier extra-form and two-surplus reductions](projections.pdf), and [Wu and Peng’s weighted root lemma and its pivot alternatives](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex).

The original matrix gives the two bases of coordinate forms and rows. A functional on the dual space is evaluation at a vector, so a witness on the union gives exactly the desired vector. The [rank-one argument of the SII MathRSI team](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/paper.tex) gives the affine version at the same order. Conversely, zero exclusions give the original statement.

### What the additional constraints do

* At rank 18, two disjoint weights of eight survive the numerical tests. Equality in the cohomological bounds controls every continuation with a chosen pivot. At the last contraction another permissible pivot would require eight distinct points on a line with only five available positions.
* At order 23, the projection calculation leaves 310 profiles. In the seven-check case an ordinary distance test misses restrictions on overlapping supports of check equations and on the targets that can be chosen by a local witness. The [integer verifier](pivots/verify7.py) uses incidence bounds and counts the last coordinate of an augmented code. The exact positive lower numerators are 29012140832202058998848 and 121179155305018722712276. Dividing by the certificate scale and by four times 5⁷ gives at least 93 and 388 solutions after rounding up. These are counts in the projected systems.
* The [dimension-15 rational point](dimension15/README.md) still illustrates a different loss of information. The 354 occupancy checks pass, but the table lacks the integral orbit counts and the covariance identities of an actual matrix and its inverse. The earlier proof removes both ranks using short circuits and full relation cosets. Rejecting one rational point in isolation would be insufficient.

### Verification and credit

The [source archive](pivots-arxiv.zip) contains the auxiliary data and [replay instructions](pivots/README.md). Three pdfLaTeX passes from a clean extraction with shell escape disabled produced the 23-page PDF. All pages were inspected. The checks cover 11,251 partitions for the extra form, 45,015 for order 23, all 32,768 six-vertex graphs, six searches for ten points, and 175,976 normalized four-dimensional column sets. Among the latter, 47,980 have vanishing first coefficient. There are 732 exceptional ninth points and at most one per set. The [matrix test](pivots/matrix.py) uses direct multiplication in 12,000 translated order-two cases and on 16 deterministic invertible examples of order 23, with the ternary failure as a negative control.

[Lean 4.19.0 and Std](pivots/Profiles.lean) check the compressed projection parameters, support arithmetic, some numerical steps of the incidence argument, and the final inequalities from the residual bounds. [The separate transfer proof](pivots/Transfer.lean) and [matrix callers](pivots/Acceptance.lean) prove the homogeneous and affine matrix assertions equivalent at a fixed order, including an explicit ZMod 5 specialization. The printed axiom reports contain at most `propext`, `Classical.choice` and `Quot.sound`. The new Lean files use no `sorry` or problem-specific axioms. The cohomology, geometry, transform computation and bounded existence theorem remain outside this Lean verification.

Three fresh-context Codex reviews separately checked the rank-18 theorem, the other projection cases and the seven-check system. The first reproduced the five profiles and gave the short inequality proof now used in the text. The second found an incorrect heading for the search depths. The corrected table reports calls at four, five and six selected points, including the rank-five rows. An independent projective search and direct polynomial multiplication reproduced the counts. The last review independently reconstructed the character transforms using the quadratic equation for a fifth root plus its inverse, checked their squares and reproduced the two integer bounds. These are internal proof checks. Nazeeh Abdul-Hadi directed the investigation, specified its starting reductions at dimension 15 and required independent and formal checks. OpenAI Codex developed the proofs, verification code and manuscript.

The 20 December search included [the current problem listing](https://aixiv.online/problems/alon-jaeger-tarsi-conjecture), [Wu and Peng](https://aixiv.online/abs/2612.07124), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), preprint and repository searches and the proof threads listed below. No verified unrestricted resolution, counterexample, or matching order-23 or rank-18 extra-form theorem was located. This is a bounded search and makes no priority claim. The dimension-24 argument above continues from this point.

## Previous result through order 22

[Affine fibres and nowhere-zero vectors over the five-element field](fibres.pdf) · [LaTeX](fibres.tex) · [Source and checks](fibres-arxiv.zip) · [Lean arithmetic](fibres/Profiles.lean)

[Collisions in projections and nowhere-zero vectors in dimension twenty-one](collisions.pdf) by Nazeeh Abdul-Hadi · [LaTeX](collisions.tex) · [Source and checks](collisions-arxiv.zip) · [Lean arithmetic](collisions/Profiles.lean)

[Projections and nowhere-zero vectors over the five-element field](projections.pdf) by Nazeeh Abdul-Hadi · [LaTeX](projections.tex) · [Source and checks](projections-arxiv.zip) · [Lean arithmetic](projections/Profiles.lean)

[Nowhere-zero vectors over the seven-element field](seven.pdf) by Nazeeh Abdul-Hadi · [LaTeX](seven.tex) · [Self-contained arXiv package](seven-arxiv.zip) · [Exact arithmetic](seven/check.py) · [Lean statement](formal/Sharp/Field.lean)

[Irredundant coset covers and the Alon–Jaeger–Tarsi problem](generic.pdf) by Nazeeh Abdul-Hadi · [LaTeX](generic.tex) · [Self-contained source package](generic-arxiv.zip) · [Checks](generic/) · [Lean 4 proof and replay](formal/)

[The new paper](fibres.pdf) starts from the [order-21 result](collisions.pdf), [one extra form through rank 17](projections.pdf), the earlier small-surplus exclusions and [Wu and Peng, Lemma B](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex). It proves the homogeneous conclusion for the union of the coordinate forms and the rows of the actual invertible matrix. The [MathRSI rank-one argument](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/paper.tex) then gives arbitrary input and output exclusions. Setting both vectors of exclusions to zero gives the original statement.

The order-21 weight-eight contraction would ask for the extra-form theorem one rank too high. Section 2 instead excludes eight labels of rank five directly. Section 3 works with distance eight and excludes all nine multiplicity patterns on ten or eleven positions. Section 4 solves directions with two forbidden values before homogenizing. Section 5 bounds the conditional probability of a forbidden value by 11/45 using a quadratic character sum. This argument is independent of the larger enumeration.

### Checks, limitations and credit

Use the [replay commands](fibres/README.md) here or in the source archive. The final PDF was built with shell escape disabled in three passes from an extracted archive and all 17 pages were inspected.

* Python checks 33,103 weight partitions, of which 412 survive on 19 triples. It checks four slope cases, eleven coefficient rows of rank three, 38 Fourier inequalities and four character identities.
* The optional C++ enumeration gives 352 and 176 normalized lifts. It tests 13,516,800 fibres. The largest conditional fractions are 504/2360 and 503/2361. A separate implementation with centered three-element lists reproduced both counts and fractions.
* Lean 4.19.0 with Std checks the compressed parameter table, the two numerical deductions on the tails, and arithmetic for the character estimates and the union bound. The axiom reports for the table and Fourier comparisons are empty. The other reports use at most `propext`, `Classical.choice` and `Quot.sound`. The geometric proof, application of the projection lemma, Fourier inversion and the order-22 theorem are outside these checks.
* In the repository, `python3 -I -B fibres/matrix.py` tests the transfer on 480 invertible matrices of order two and every translated output shift at five, giving 12,000 cases. It also checks original and affine witnesses by direct multiplication for 16 deterministic examples of order 22. The ternary two-by-two failure serves as a negative control. These tests are examples, separate from the universal proof.
* The earlier chart enumeration, both dimension-15 rational checks, all 354 occupancy inequalities, `check_higher.py`, the order-20 and order-21 projection programs and the order-21 C++ searches were replayed. The two covariance minors of the [stored rational point](dimension15/README.md) are negative on primal bins (7,9) and dual bins (4,5). The one-extra-form argument for ranks eleven and twelve uses the short-relation inequalities and the complete coset calculation after compression. The defect in a single rational point alone would not prove the matrix theorem.

Three fresh-context Codex reviews covered the pencil argument, the projection and counting steps, then the revised proof as a whole. The first identified a shared counting error in two cases. Five active labels in dimension five allow **two** additional marks under slack three. In pattern 112223 a second independent relation leaves room for none, and otherwise two marks can spoil at most two choices. In 32222 a midpoint line missing the fixed target determines one common edge, with no uniqueness assumption on the marks. The final review independently reproduced the arithmetic and found no outstanding gap under the stated inputs. These are internal reviews. Nazeeh Abdul-Hadi directed the investigation, specified the initial reductions and required independent and formal checks. OpenAI Codex developed the arguments, code and manuscript.

The 20 December 2026 search covered current papers and preprints, repository, issue and commit searches, [MathOverflow](https://mathoverflow.net/questions/311958/a-nowhere-zero-point-in-a-linear-mapping-conjecture), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), the [Davis project thread](https://github.com/1337isnot1337/solved-conjectures/issues/303) and the public sources below. [Wu and Peng](https://doi.org/10.5281/zenodo.25404077) explicitly leave the unrestricted case at five open. No verified unrestricted resolution at five, counterexample or matching prior order-22 theorem was located. Search coverage cannot prove priority. The two support bounds admit a rank-four projection with weights 4,4,4,4,5. Section 7 of the order-23 proof excludes it by allowing a second choice of pivot. A feasible numerical profile need not come from a blocking matrix.

## Earlier proof through dimension 21

The coordinate forms and the rows of A are two labelled bases. A functional nonzero on all their labels is evaluation at a vector x with all coordinates of x and Ax nonzero. Section 7 of the [paper](collisions.pdf) then applies the [MathRSI rank-one reduction](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/paper.tex) for arbitrary forbidden values.

A first failure in dimension 21 would have evaluation distance at least nine and second generalized Hamming weight at least twelve. The proof uses the extra-form theorem only through rank 17. Two reductions are particularly important. The first partitions the labels of a hypothetical dense seven-dimensional subspace into three groups. The second selects three differences in a projection whose span misses the labels already in the contracted space. The other surviving case of the projection test contradicts the [quinary code bound](https://www.moi.math.bas.bg/moiuser/~iliya/pdf_site/DIS_MAIN_iliya.pdf#page=175) used in the earlier paper.

### Independent checks and formal scope

Use the [replay instructions](collisions/README.md) with Python 3.11 or later, GCC or Clang with C++17, and Lean 4.19.0. The seven files in the [submission archive](collisions-arxiv.zip) include all the ancillary code. Only the LaTeX source is needed to build the paper.

* The projection calculation enumerates 23,374 sorted partitions and leaves eleven triples. The [Lean file](collisions/Profiles.lean) uses kernel reduction for the compressed table, with no axioms. Its two tail inequalities are one further theorem using only propext, Classical.choice and Quot.sound.
* For ten positions, all 1,608,309 normalized completions have a partition passing the deletion-rank test. An independent enumeration ordered the parts by size and reached the same conclusion.
* The selection search uses seven configurations of marks in ranks four and five. The first-point orbit counts are 54, 40, 15, 80, 29, 71 and 24. No search reaches eight points. A separate search fixing a basis among the eight points instead of normalizing the marks also found no solution.
* The last search checks the two possible largest hyperplane sizes for thirteen columns. Its initial direction counts are 111 and 90. A calculation using projective joins of differences reproduced the full call counts. This verifies a known coding obstruction, with no new coding bound claimed.

Three fresh Codex reviews separately checked Sections 1–4, Sections 5–7 and the finite programs. They accepted the argument in their respective scopes. The text specifies the space of global evaluations in the witness count to avoid conflating a linear subspace with its subset of witnesses. These are independent readings within the project. Lean does not verify the geometric reasoning, the C++ searches or the order-21 conclusion. Nazeeh Abdul-Hadi directed the investigation, specified the original reductions and requested independent and formal checks. OpenAI Codex developed the proofs, programs and manuscript.

The 19 December recheck of public papers, repository and commit searches, [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), [ProofAtlas](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/) and the [public discussion](https://github.com/1337isnot1337/solved-conjectures/issues/303) yielded no verified unrestricted solution at five, counterexample or earlier matching order-21 matrix theorem. This is a bounded search, with no priority claim. This left order 22 at the time. For example, applying the order-21 weight-eight contraction one order higher would leave a problem with an extra form in rank 18, outside the current theorem.

## Earlier proof through dimension 20

The coordinate forms and the rows of an invertible matrix form two labelled bases of the dual space. A functional on this space is evaluation at a vector x. Nonvanishing at the labels says exactly that all coordinates of x and Ax are nonzero. With t = Aα − β, choose nonzero c so A + ct e₁ᵀ is invertible. A homogeneous witness z for that matrix gives x = α + z/(cz₁) with xᵢ ≠ αᵢ and (Ax)ᵢ ≠ βᵢ. This last step is due to [MathRSI](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/paper.tex).

The proof uses [Wu and Peng, Lemma B](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex) on a minimal vanishing product. It first excludes blocking lists of 28 labels in rank 13 with at most twice the dimension in each proper subspace. It then proves the one-extra-form assertion through rank 17, followed by the matrix cases 18, 19 and 20. The [earlier proof](nowhere-zero.pdf) supplies the starting bounds. The [small-support paper](supports.pdf) supplies several local arguments. The new proof checks their rank ranges.

The last obstruction uses the dual distance as well as the minimum distance. A quinary [15,5,9] code [exists](https://www.codetables.de/BKLC/BKLC.php?k=5&n=15&q=5). Independence of every four generator columns would give a [15,10] dual of distance at least five, contrary to the [known upper bound](https://www.codetables.de/BKLC/BKLC.php?k=10&n=15&q=5). See [Bouyukliev, proof of Theorem 7.16](https://www.moi.math.bas.bg/moiuser/~iliya/pdf_site/DIS_MAIN_iliya.pdf#page=175) for the shorter [13,8,5] obstruction. The paper includes a direct finite proof of the needed special case. No new coding bound is claimed.

### Replay and scope

Run the following commands here with Python 3.11 or later and Lean 4.19.0. In the extracted paper archive, replace `projections/` with `anc/`.

```sh
python3 -I -B projections/check.py
python3 -I -B projections/cap.py
lean -j1 -DwarningAsError=true projections/Profiles.lean
```

* The direct enumeration examines 50,561 weight partitions and agrees with the six rows of Table 1. The same script checks 1,600 normalized list assignments in the parity plane and 4,368 five-point subsets of the projective torus.
* The affine search has 90 initial directions. The numbers of calls at sizes 2 through 9 are 90, 3,190, 27,981, 2,144, 0, 0, 0, 0. A separate calculation using proportionality after projection from each point at infinity reproduced the counts. A search with a different coordinate order again found no completion.
* The six kernel reductions in [Profiles.lean](projections/Profiles.lean) have empty axiom reports. They verify the arithmetic of Table 1 only. The matrix implication, the geometric lemmas, the independent-face argument and the search are outside these six checks. The general [Lean theorem for other fields](formal/Sharp/Field.lean) excludes exactly five among field sizes at least four.
* Separate Codex reviews of the geometry, the matrix induction and the finite checks found no remaining gap within their scopes. The manuscript now specifies the surplus of the zero subspace and gives the eight-point partition argument by hand. These were bounded reviews within the project. Nazeeh Abdul-Hadi directed the investigation and specified the initial reductions and verification goals. OpenAI Codex developed the projection argument, prepared the programs and drafted the text.

The search on 19 December included papers, repository and commit searches, [ProofAtlas](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/), [Left to Solve](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/) and the [public proof thread](https://github.com/1337isnot1337/solved-conjectures/issues/303). I did not locate a verified unrestricted proof at five, a counterexample or an earlier matching matrix theorem through twenty. This search does not establish priority. The arithmetic exclusions depend on the dimension. The subsequent paper above settles order 21.

## Unrestricted dimensions outside the five-element field

For every finite field of order at least four **other than five**, every invertible square matrix A and any input and output exclusions a and b, there is an x with xⱼ ≠ aⱼ and (Ax)ᵢ ≠ bᵢ for every j and i. Taking a = b = 0 gives the original nowhere-zero vector. The theorem includes proper finite extensions in characteristics five and seven. The polynomial argument for nonprime fields follows [Alon and Tarsi](https://doi.org/10.1007/BF02125351). See also [Jafari](https://arxiv.org/abs/2608.23647) for multiple mappings and prescribed values over extensions.

For every odd prime p, the [one-frequency paper](seven.pdf) proves that an irredundant cover by m affine hyperplanes of rank r satisfies **pʳ hᵐ⁻¹ ≤ pᵐ⁻¹** for h = (p − 1)/2. Near the tangent nodes, complex weights of arbitrarily small argument cancel one frequency. Their products have strictly positive real parts. After deleting any one label, the tensors of the remaining letters span on every fibre simultaneously for generic parameters. At seven the ratio 7/3 lies below √7. The resulting inequality and a line through a private point give m ≥ 2r+3 for all p ≥ 7. Thus the matrix problem in this range permits two more proper affine hyperplanes to be forbidden.

The [coset paper](generic.pdf) gives another estimate for the same covers. For every odd prime p they satisfy **pʳ ≤ 3ᵐ⁻²**. The first step replaces separate open sets of positive weights by a common open set of maximal ranks. It uses the rank of the concatenated column matrix as well as each of the two ranks separately. The second step uses the squared tangents of the half set of nontrivial angles. The off-diagonal sums vanish by interpolation. Evaluating another interpolation identity at negative squares and integrating makes both diagonal blocks strictly negative definite. The alternative proof of this ratio in Proposition 3.3 uses two complementary matrices. A signed permutation at each frequency gives strict negativity of the diagonal blocks. The orthogonality of the row spaces cancels the mixed block throughout the parameter space.

For m ≥ 2 cosets covering a finite abelian group irredundantly, the index of the intersection of the underlying subgroups is at most **max(2ᵐ⁻¹, 3ᵐ⁻²)**. The bound is sharp for m = 2, 3 and 4 and strict for m ≥ 5. The proof reduces to prime-field covers using maximal subgroups and an induction on slices, following the reductions of [Szegedy](https://arxiv.org/abs/math/0411244) and [Nagy, Pach and Tomon](https://doi.org/10.1090/tran/9483). This establishes the logarithmic bounds of Conjectures 2 and 3 in Szegedy’s preprint for finite abelian groups. The claims concern the size of the intersection index and the finite abelian setting.

The seven-element paper improves the general index estimate to **strictly less than (5/2)ᵐ⁻¹** for m ≥ 2. For the ternary step we checked the exact support threshold in [Yu, Theorem 7(A)](https://arxiv.org/pdf/2510.01300v2#page=5) at k = 0 and the signed lists in [Zhou, Corollary 8](https://hexagonmath.org/pdf/2612.03157v1#page=6). In codimension d the threshold is 4d − 2. Neither result is used in the matrix proof.

### Scope of formal verification

[Sharp/Field.lean](formal/Sharp/Field.lean) states the affine and homogeneous conclusions using the actual entries of the input matrix. The proof takes only the field and size conditions, finite index type, matrix, invertibility and the prescribed values as applicable. [Sharp/Seven.lean](formal/Sharp/Seven.lean) proves the two extra exclusions. [Sharp/Bound.lean](formal/Sharp/Bound.lean) handles the single-deletion bound for p ≥ 5, using polynomial paths and a real recurrence with auxiliary offsets. [Sharp/Hyperplanes.lean](formal/Sharp/Hyperplanes.lean) verifies the two-deletion estimate for all odd primes. [Sharp/Group.lean](formal/Sharp/Group.lean) proves the maximum bound and strictness in the coset paper. The improvement to base 5/2 in the seven-element paper is a written argument, as are the lower bounds for the two rank ratios.

The earlier [finite systems](formal/Generic.lean) and [coordinate callers](formal/Audit.lean) remain in the replay. Their proof keeps all m members in the count and handles primes from 11 on together with proper extensions.

The replay used Lean 4.19.0 and [Mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The 70 project modules are reachable from the callers. The [replay record](formal/replay.txt) lists all 70 source digests and 113 axiom reports. The final run checked the import paths and source bytes in the repository, including all three coordinate statements. The two generators reproduce all seven data modules. The numerical proofs use kernel reduction and exact real inequalities. [Instructions and module guide](formal/README.md)

### Independent checks

A fresh-context Codex review rederived the single-frequency argument, the two additional exclusions and the finite abelian application. It independently matched all 2,900 exact moment identities at odd primes through 31, all 98,784 invertible affine maps of the plane at seven with minimum 24 admissible points, and all 200 rank-128 deletion fibres modulo 1009 for an eight-line cover at five. Direct elimination and the faster implementation in the archive gave identical results.

Several fresh-context Codex reviews checked the local rank argument, the signed pairs, the perturbation on the moment curve, the squared-tangent sign argument, the group induction including the ternary equality case and the sharp ratio obstruction. A separate reader reviewed the Lean statements and proof graph and independently recomputed the finite arithmetic. These checks were internal to this project. They do not constitute external peer review.

Run the following from this directory with Python 3.11 or later and Node.js. Both archives contain the manuscript with its embedded bibliography and the optional Python checks for that paper. The other programs below use the repository checkout.

~~~sh
python3 -I -B package_seven.py
python3 -I -B seven/check.py
python3 -I -B package_generic.py
python3 -I -B generic/check.py
python3 -I -B generic/tangents.py
node generic/bounds.mjs
node generic/slices.mjs
python3 -I -B formal/independent.py
~~~

* [Printed data](generic/check.py) checks all nonzero frequencies in the tables at 13 and 17, the signed permutations and the strict costs. It exercises 21,576 configurations at prime orders from 7 through 101. The proof for arbitrary primes is symbolic.
* [Squared tangents](generic/tangents.py) uses only integers to isolate all positive zeros of the polynomial obtained by dividing the imaginary part of (1 + ix)ᵖ by x. They are the tangent magnitudes. At the nine primes from 5 through 31 it verifies 73 root isolations, 64 mixed moments by enclosure, 73 strict positive pivots for the negated blocks and 146 signed permutations. Exact vanishing of the mixed moments follows symbolically in the paper.
* [Group and matrix tests](generic/bounds.mjs) enumerate 93,196 irredundant covers by proper cosets in the abelian groups of orders 2 through 12. All 239 equality cases with m ≥ 3 have m = 3 or 4. The code checks 624,071 deletions against the intersection and 375 two-deletion rank tests over the field of order 1009. It checks the original affine conditions for all 181,440 invertible matrices of order three over the field of order four and all 64 output shifts after input translation. Floating-point tests of signs and moments are diagnostics only.
* [Slice tests](generic/slices.mjs) independently follow 1,748,348 choices of enlargement, 1,782,316 initial subcovers and 561,187 slice steps.
* [Integer replay](formal/independent.py) reads the eight hashed Lean sources directly. It checks seven root brackets, 19 small-prime systems with 1,855 enclosure tests, 214 line and 223 plane positivity checks, 18,660 signed convolution coefficients and 6,940 pairs of dilations and translations for the four explicit scalar alphabets. It uses neither of the data generators.

The 9-page seven-element paper and the 16-page coset paper were compiled directly from fresh extractions of their respective archives with three pdfLaTeX passes and shell escape disabled. The final pass had no warnings or overfull or underfull boxes. All rendered pages were inspected. No arXiv submission is implied.

### Remaining problem and prior art

The lower bound in Theorem 3.2 rules out an improvement by optimizing the stated locally balancing rank ratio alone. At a generic parameter two opposite modulations of a d-dimensional space have zero intersection, by applying the frequency 2b condition at a suitable point. At frequency b both modulations lie in the orthogonal complement of the original space. Hence every such system has at least 3d columns. Theorem 3.2 attains it at every odd prime. The single-frequency method escapes this obstruction at seven. Its own lower bound in Proposition 2.2 of the seven-element paper forces a ratio at least 5/2 at five, which exceeds √5. The general case at five remains unresolved here.

The [MathRSI affine reduction](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/paper.tex) converts a homogeneous result for all invertible matrices of a fixed order into the affine result at that order. After translating the input, replace A by A + c t eᵢᵀ for a suitable nonzero c and the desired shift t. Its determinant is affine in c and nonzero at zero. If the witness is x, rescale it by 1/(c xᵢ) to obtain the shifted one. Applying this to the affine fibres paper gives affine avoidance at five through twenty-two. The [MathRSI transpose reduction](https://github.com/lisresearchgroup/math-rsi/blob/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt/formal/Task/TransposeHalf.lean) then gives the symmetric case through 45. [Oli Research](https://github.com/skishore23/Oli-Research/blob/aa02930ce4c62a2c370f0baf27ea2b9fb4a9be75/studies/alon-jaeger-tarsi-uniform/MANUSCRIPT.md) reports a uniform coefficient result through 7·2ᵖ⁻⁴ − 2, hence through 54 at seven. The MathRSI reduction and the Oli manuscript were read separately. The external Lean projects were not rebuilt here.

On 19 December the renewed search found [Peiwei Wu and Qian Peng, Independent-face cohomology and the Alon–Jaeger–Tarsi conjecture over F₇](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/main.tex), version 1.1.0. They prove nonvanishing for products of 2-sparse lists in the Frobenius-truncated symmetric algebra at p ≥ 7. The coordinate forms and the rows of an invertible matrix together obey the density hypothesis. Reduction modulo Xᵢᵖ − Xᵢ preserves the surviving top coefficient after arbitrary translations. This gives the same affine conclusion without the two extra exclusions. Their Theorem 2 gives sufficient conditions at five. The full two-basis assertion there is explicitly left open. The two proofs at seven use different arguments. No priority claim is made.

We checked the weighted root lemma from its restriction complex, including the shift on the polynomial side of the exact sequence, and the projection potential in the proof of Theorem 1. A replay of [their verifier](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/verify.py) passed 414 pivot tests, the 31 and 57 minimal rank-two vanishing lists at five and seven, and the normalized three-dimensional basis tests. The [export](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/releases/tag/v1.1.0) and all eleven Lean sources matched the [manifest](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/audit/verification_manifest.txt). A local replay of the exported proof with Nanoda checked 26,088 declarations using only the three standard axioms. We inspected the [matrix statements](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/lean/AJTF7Lean/SpecGate.lean). This replay checks their published export. We did not rebuild their Lean 4.35.0 project from source. Our own Lean 4.19.0 proof imports none of it.

The 19 December recheck covered current paper and literature searches, GitHub repositories, commits and issues, the six comments in the [Davis discussion](https://github.com/1337isnot1337/solved-conjectures/issues/303), [ProofAtlas](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/) and [Left to Solve](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping). No unrestricted resolution at five or counterexample was verified.

The 17 December recheck included papers, public commits and repositories, the [Davis project discussion](https://github.com/1337isnot1337/solved-conjectures/issues/303), [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/), [ProofAtlas](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/) and the prior sources below. For the cover conjectures the published [Nagy–Pach–Tomon paper](https://doi.org/10.1090/tran/9483) gives the earlier bound of order r log p / log log p. A [separate preprint](https://arxiv.org/abs/2205.03389v2) announcing a logarithmic bound was withdrawn because of an error in Claim 4.5. The search found no verified prior unrestricted resolution, counterexample, matching three-prime proof or unwithdrawn proof of the two logarithmic conjectures. Search coverage cannot establish priority.

## Earlier papers

[Nowhere-zero vectors and small hyperplane covers over the five-element field](nowhere-zero.pdf) by Nazeeh Abdul-Hadi proves the matrix conjecture through order seventeen, the one-extra-form assertion through rank fifteen over F₅, and two bounds for sparse hyperplane covers. [LaTeX](nowhere-zero.tex) · [Source package](nowhere-zero-arxiv.zip)

[Small supports and restricted grids in the Alon–Jaeger–Tarsi problem](supports.pdf) · [LaTeX](supports.tex) · [Self-contained arXiv package](supports-arxiv.zip) · [Order-eighteen certificates](pencils/README.md)

[Cyclic flats and nowhere-zero vectors in positive characteristic](cyclic.pdf) · [LaTeX](cyclic.tex) · [Self-contained arXiv package](cyclic-arxiv.zip) · [Exact examples](cyclic_check.py)

[Positive matrix weights for the Alon–Jaeger–Tarsi problem](matrix-weights.pdf) · [LaTeX](matrix-weights.tex) · [Self-contained arXiv package](matrix-weights-arxiv.zip) · [Exact checks](matrix-weights/)

## The prime fields of orders 19, 23, 29 and 31

Theorem 1.1 of the matrix-weight paper allows a separate forbidden value in every input and output coordinate of an arbitrary invertible matrix. At zero it gives the original conjecture. For 19, 23, 29 and 31 the proof uses new systems of matrix weights. At primes at least 37 the scalar systems are from [Peng and Wu](https://github.com/zxcipo753/alon-jaeger-tarsi-all-primes-at-least-37/tree/2e069587999e6eb9169818ad57d84a95aedbe86b). The affine translation argument with two deletions is due to [Wu and Peng](https://github.com/zxcipo753/alon-jaeger-tarsi-below-thirty-seven-barriers-and-codes/tree/c0672ffcbff6ce13cbb7d13d96ad0fa08e44a9e6).

For a minimal cover, let m count its labels and r denote the rank of its normals. The proof shows that pʳ ≤ (s/d)ᵐ⁻², where d is the common matrix size and s is the sum of the ranks over the letters. The two lists of normals are independent separately, so m ≤ 2r. The strict inequalities s² < pd² in the following table give the contradiction.

| p | d | s | Frequencies up to sign | Positive blocks | Leading minors | Lower bound in millionths |
|---|---|---|---|---|---|---|
| 19 | 3 | 13 | 9 | 72 | 117 | 47,225 |
| 23 | 3 | 14 | 11 | 88 | 154 | 51,078 |
| 29 | 3 | 16 | 14 | 112 | 224 | 53,162 |
| 31 | 2 | 11 | 15 | 165 | 165 | 1,000,000 |

Run these commands here with Python 3.11 or later. The first two checks are also available as `interval.py` and `cyclic_ring.py` in the archive’s `anc` directory. The third reads the printed tables directly from the repository’s TeX source.

~~~sh
python3 -I -B package_matrix.py
python3 -I -B matrix-weights/interval.py
python3 -I -B matrix-weights/cyclic_ring.py
python3 -I -B matrix-weights/printed.py
~~~

The first calculation uses outward-rounded integer intervals, Gaussian elimination and leading principal minors. The second expands determinants in an integral cyclic group ring, checks 6,375 coefficient equations and certifies signs with polynomial derivative bounds. The third uses quadratic forms at coordinate vectors and their pairwise sums, expands maximal minors by recursion on column subsets and checks all 12,750 coefficients for both signs. It compares all four TeX tables to the JSON input. All 49 square systems pass and all 660 leading minors exceed 1/25. The proof gives slightly rounded lower bounds for ease of reading.

Two fresh-context Codex reviews considered the case of 31 and then the full four-prime argument. They checked the private hyperplanes, invariance of subspaces, rank count and reduction from the matrix statement. The second review independently derived the third calculation. It pointed out that the semicircle obstruction should explicitly choose the standard primitive root. The final paper makes this choice and records the row permutations in the polynomial check. These internal reviews do not amount to external peer review. The source archive was compiled in a fresh directory with three pdfLaTeX passes without shell escape, and each page of the PDF was inspected. No arXiv upload is asserted.

[Lean 4](formal/README.md) proves an all-dimensional implication from a finite family of weighted directions with exact translated cancellations to affine matrix avoidance. It proves the version of the count retaining all m labels. For the strict inequality here this suffices. The complete matrix replay now also supplies the numerical constructions. The sharper exponent m − 2 is proved in the paper.

The method alone has a quantitative obstruction at five. Every interval of two consecutive residues must carry subspaces spanning the whole space. Summing forces s/d ≥ 5/2 > √5. This rules out this choice of rank criterion at five. It says nothing about whether a counterexample exists.

## The cyclic-flat criterion

Theorem 1.1 of the third paper gives the conclusion in arbitrary dimension for two classes of representations in characteristic at least five. The criterion in Theorem 2.1 uses the spaces of relations and evaluations supported on opposite sides of a cyclic flat. It is sufficient. Its homology condition has been proved for simultaneous coordinate bases in Proposition 2.3, including the two stated classes. It remains unproved in general.

The argument adapts the [characteristic-zero logarithmic period proof](https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/) in Cinna Davis’s project, written by OpenAI Codex. The cohomology comparison uses [Liu’s logarithmic vanishing and tautological sequences](https://arxiv.org/abs/2511.00696) and [logarithmic Cartier theory](https://websites.umich.edu/mmustata/NotesIntroSing.pdf). The consequences include list avoidance and cases of [DeVos’s partition question](https://www.sfu.ca/~mdevos/papers/pliant.pdf). The separate [AJT research discussion in Davis’s repository](https://github.com/1337isnot1337/solved-conjectures/issues/303) records further partial progress. No priority claim is made.

Two rounds of independent fresh-context Codex review checked the proof. In the first round the reviewers found two errors. The passage to the logarithmic tangent bundle uses exterior pairing. Also, an argument about how a weight changes when one element is added fails for symmetric powers because their factors can repeat. The final proof uses that argument only for exterior powers. It compares the two Koszul resolutions at weight zero before evaluating at the all-ones vector. Separate readers checked the corrected geometric argument and the combinatorics, including the transfer to an affine witness. These checks are internal, with no external refereeing implied.

Run the following from this directory with Python 3.11 or later. The second command also works in the extracted archive’s `anc` directory.

~~~sh
python3 -I -B package_cyclic.py
python3 -I -B cyclic_check.py
~~~

The program uses elimination over F₅ and F₇, computes the chain dimensions and boundary ranks in small examples, and tests coefficient pairs, repeated-row permanents and affine avoidance independently. The input translation reduces the last check to varying every output target over the nonzero input grid. In a four-dimensional example the degree-two complex has 122, 83 and 20 dimensions in positive chain degrees, with differential ranks 59, 63 and 20. A separate reviewer tested all 480 invertible matrices of order two over F₅, including the 64 with zero original permanent. The proof does not depend on computation. The geometric theorem has no Lean formalization here. The archive was built from its single AMS article and inspected after a clean three-pass pdfLaTeX build without shell escape.

### Lean proof of the coefficient implication

[Certificate.lean](formal/Certificate.lean) proves the implication from a top coefficient to a vector over any field with the specified finite grid. It also proves the homogeneous specialization on a finite field and the implication from the row coefficient in (1.1) for equal-sized index sets. It uses Mathlib’s combinatorial Nullstellensatz. The three theorems take coefficient nonvanishing as an explicit premise. They do not assume an avoidance theorem or prove coefficient existence for arbitrary matrices.

The file compiled with warnings as errors using Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All three axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The [replay notes](formal/README.md) distinguish the local source build from the optional Lake setup.

### The order-eighteen reduction and the prime-field restriction

The second paper starts from an assumed matrix failure and the first paper’s cover theorems. It excludes small two-dimensional supports by restricting the forms to affine planes and contracting actual subspaces. In Section 7, counting dependencies on the same subsets in a code and its dual eliminates the need for a separate numerical optimization. Section 8 gives initial packing bounds. Section 9 uses the positive kernels of the Johnson scheme, incidence bounds through each projective word and point–line identities on each three-dimensional subcode. It requires at least 155,004 pencils on 13–15 positions and 4,416 three-dimensional subcodes on 14–17 positions. At distance ten the counts increase to 164,441 and 7,658. The calculation leaves simultaneous realizability unresolved.

From the problem directory or from `anc` of the second archive, run all four exact checks with Python 3.11 or later.

~~~sh
python3 -I -B pencils/replay.py
python3 -I -B pencils/audit.py
python3 -I -B pencils/incidence.py
python3 -I -B pencils/incidence_audit.py
~~~

For Section 8 the ordered and triangular replays agree on all three numerators and both maximal charges. Both reject an added graph term in the distance-eleven file. The ordered check also verifies the affine line distributions and cyclic gaps. Separate fresh-context Codex reviews examined the contractions, the case of support twelve, the small-support counts, the dense-subspace argument and the Fourier claims. A review caught a potential undercount of secants through one marked point. The proof counts the secants at each such point separately. The bound still gives the required strict inequality. These are internal checks.

For Section 9 two implementations agree on the fourteen bounds. The second uses falling factorials, ordered weight pairs and labelled projective lines. A fresh-context Codex review reproduced the bounds with polynomial recurrences and a dynamic program on multiplicity histograms. It checked the 31 projective lines and all point pairs, and tested all 361 unsymmetrized split equations on six diagonal copies of the matrix with rows (1,0,0), (0,1,1), (1,0,1) over F₅. The example has 2,176,782,336 full-weight words. Retaining that cell tests precisely where the matrix failure hypothesis enters. The review accepted the earlier geometric inputs and identified an ambiguous diagnostic for the distance-nine case in the earlier replay. The corrected output reports the exact distance used by the circuit bound. This is internal verification.

Section 10 gives a common set of output hyperplanes for all one-coordinate enlargements and common rescalings of each specified grid. This set can change with the independent dilations, so the argument does not exclude an unrestricted cover. The fibre result there assumes a homogeneous obstruction chosen first by minimum length and then by maximum rank.

For the optional Lean 4.19.0 checks, work in `lean` with `HigherWeights.olean` and `Higher.olean` built as below, or follow the self-contained instructions in the second archive.

~~~sh
export LEAN_PATH=.
python3 -I emit_pencils.py | cmp - PencilWeights.lean
lean -DwarningAsError=true -o PencilWeights.olean PencilWeights.lean
lean -DwarningAsError=true -o Pencils.olean Pencils.lean
python3 -I emit_eleven.py | cmp - ElevenWeights.lean
lean -DwarningAsError=true -o ElevenWeights.olean ElevenWeights.lean
lean -DwarningAsError=true Eleven.lean
python3 -I emit_incidence.py | cmp - IncidenceWeights.lean
lean -DwarningAsError=true -o IncidenceWeights.olean IncidenceWeights.lean
lean -DwarningAsError=true Incidence.lean
~~~

All twelve `#print axioms` reports for this paper were empty. The new file `Incidence.lean` checks the four unconditional entries of Table 2 by kernel reduction. The Python replays include every conditional row. These checks concern numerical inputs and comparisons. They do not formalize the enumeration algorithms, geometry, Fourier arguments or deductions from a matrix. Run `python3 -I -B package_supports.py` to rebuild the archive. Three pdfLaTeX passes from a fresh extraction with shell escape disabled produced the distributed PDF. All 27 pages were inspected.

## What the order-seventeen calculation establishes

The coordinate forms and the rows of A are two labelled bases. A witness for their union is evaluation at precisely the vector required in the problem. In a failure, the full-weight cell of the evaluation code vanishes. The paper proves the required distances and intersection restrictions before using code counts. In rank eleven with two surplus labels the arithmetic requires at least 178 five-circuits against an upper bound of 27. In rank thirteen with one surplus label the corresponding bounds are 104 and 35. In order sixteen they are 60 and 49. The next three bounds are 77 against 40 in rank fourteen with one extra label, 90 against 65 in rank twelve with two surplus labels, and 86 against 56 in matrix order seventeen. In the matrix calculations the upper triangle counts each five-circuit twice after averaging orientations. In the unsymmetrized calculations a five-circuit gives four dual words. In rank fifteen with one extra label the 15+11+5 split requires 45 five-circuits, while point incidences allow at most 43. The proof for larger fields uses the nonprime-field theorem of Alon–Tarsi and Yu’s bound.

The rational order-fifteen table omits a necessary rank-one covariance condition and the requirement that extensions of each outside codeword form an entire coset of a common local code. It also lacks the consequences of contracting actual subspaces and comparing circuit intersections. An impossible rational table alone would exclude only that table. The proof uses conditions on every putative matrix.

## Offline checks

From this problem directory, or from `anc` in a fresh extraction of the package, run

~~~sh
python3 -I -B check_higher.py
~~~

Use Python 3.11 or later, with assertions enabled. The program needs no solver. The combined replay includes the earlier dimension-fifteen checks, the covariance minors, rank-four classification and lift enumeration, one-exchange property of the plane partitions, and the new integer multipliers. The two implementations use different normalizations. The independent geometry program tests 25,900 normalized affine cases, reconstructs the configuration from a star, and checks the 15,625 shifts for each lift type. The independent arithmetic program computes local margins by syndrome counts and changes coset pivots. The order-sixteen audit keeps the full ordered grid. The exact numerator is 119326425090749302459555596771328 at scale 10³⁰. In [order seventeen](dimension17/audit.py) an independent implementation builds the ordered cells before identifying transposes and also counts completions of a ten-point projective frame. Among 296,010 completions, 5,978 satisfy the line bound, each with 6–15 valid partitions. The order-seventeen numerator is 170031433148585931125038208760320 at scale 10³⁰.

Several fresh-context Codex reviewers separately checked the rank-thirteen geometry, order-sixteen arithmetic, exceptional rank-four configuration, partition argument, the logical order of the inductions, the order-seventeen extension and the prescribed-circuit argument in rank fifteen. They treated specified earlier lemmas as inputs. The final text spells out the sign requirements and the minimum-subspace step flagged in those reviews. These are bounded independent checks within Codex. There has been no claim of external peer review.

## Lean 4.19.0 and paper build

The new [Lean file](lean/Higher.lean) checks eight numerical propositions by kernel reduction. One covers eight polynomial tests including rank thirteen, six assert the new local split numerators and one checks the order-sixteen bound on the ordered grid. The [next file](lean/Next.lean) adds the bounds in ranks twelve and fourteen and order seventeen. The [rank-fifteen file](lean/Extra.lean) contains two further checks for the one-extra-form argument. All thirteen `#print axioms` reports were empty. The [emitter](lean/emit_higher.py) exports the signed multipliers and histograms. No Lean proof is claimed for their enumeration, the geometric lemmas, the passage from a matrix to all hypotheses of these calculations, or the full conjecture. The older numerical files and formal transform are described below.

~~~sh
cd lean
export LEAN_PATH=.
python3 -I emit_higher.py | cmp - HigherWeights.lean
lean -DwarningAsError=true -o HigherWeights.olean HigherWeights.lean
lean -DwarningAsError=true -o Higher.olean Higher.lean
python3 -I emit_next.py | cmp - NextWeights.lean
lean -DwarningAsError=true -o NextWeights.olean NextWeights.lean
lean -DwarningAsError=true Next.lean
python3 -I emit_extra.py | cmp - ExtraWeights.lean
lean -DwarningAsError=true -o ExtraWeights.olean ExtraWeights.lean
lean -DwarningAsError=true Extra.lean
~~~

Run `python3 -I package_higher.py` in the problem directory to regenerate the source archive. It has one top-level AMS article, with the bibliography embedded, and a directory of ancillary files. The PDF was built with pdfLaTeX from a fresh extraction using three passes with shell escape disabled. The rendered pages were inspected. This is a submission package, with no arXiv submission implied.

## Prior work and scope

The [Peng–Wu preprint and verifier](https://github.com/zxcipo753/alon-jaeger-tarsi-all-primes-at-least-37/tree/2e069587999e6eb9169818ad57d84a95aedbe86b) settle all primes at least 37, including 79. For a private point of a minimal cover, translating toward an arbitrary character gives the required nonzero ratios. Choosing positive weights with the indicated Fourier zeros makes the support of the sumset invariant along each normal. The normals span, so the sumset is the entire space. The alphabet sizes contradict this. Codex checked the argument, the exceptional alphabets and the dyadic construction, and ran the authors’ finite verifier. The repository’s Lean specification was inspected without a local rebuild of their Mathlib proof.

The [Wu–Peng companion](https://github.com/zxcipo753/alon-jaeger-tarsi-below-thirty-seven-barriers-and-codes/tree/c0672ffcbff6ce13cbb7d13d96ad0fa08e44a9e6) proves further affine ranges and describes limitations on fixed alphabets. Its full deterministic verifier passed here as well. Its reported affine bounds at five and seven are eleven and forty-eight. The [MathRSI case study](https://github.com/lisresearchgroup/math-rsi/tree/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt) also reports affine avoidance through thirteen at five.

Rechecks of arXiv, GitHub repositories and the public [Left to Solve](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping), [ProofAtlas](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/) and [TCSExam](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/?filter=open) material yielded no verified general solution, counterexample or matching order-sixteen or order-seventeen proof. The [Lean4Human repository](https://github.com/lean4human/L4H-20261210-022850-8160-AlonJaegerTarsiConjecture) had an accepted problem statement without a merged proof. The [April group-ring note](https://arxiv.org/abs/2604.26320) gives a sufficient conjecture. A [withdrawn manuscript](https://arxiv.org/abs/2205.03389) was excluded as a proof source. The search is incomplete and establishes no priority. A further search on 16 December covered public papers, code and the [AJT proof discussion](https://github.com/1337isnot1337/solved-conjectures/issues/303). I found no earlier proof of all four new prime cases or of the full conjecture. That stage left five prime sizes. The 17 December paper reduced these to five and seven. The results above now leave only five.

## Contributions

Nazeeh Abdul-Hadi selected and directed the problem, specified the starting dimension, the one-extra-form reduction and the rational realizability question, and requested independent verification, formal checks and publication. OpenAI Codex developed the arguments and computational certificates in this continuation, implemented and ran the checks, performed the bounded reviews and prepared the five manuscripts and the 16 December revision of the second paper. For the fourth paper this work included the subspace argument, search for balancing matrices, exact checks and Lean development. For the fifth it included the local polynomial families, the optimal interpolation argument, the moment-curve construction, the finite abelian group bound and the all-dimensional Lean proofs. The manuscripts credit the underlying literature and prior project work.

## Earlier verification record, 11 December 2026

The [preprint](fifteen.pdf) and [LaTeX source](fifteen.tex) prove a bounded result. For every dimension through fifteen and every finite field with at least four elements, each invertible matrix admits an input and output with every coordinate nonzero. Dimension zero is vacuous. No resolution in unbounded dimension or counterexample is claimed. The [rank argument](small-covers/distance.md) gives the new step over F₅.

### Earlier preprint and offline replay

[Nowhere-zero vectors in dimension fifteen](fifteen.pdf) by Nazeeh Abdul-Hadi uses a simultaneous induction. The rank-ten list theorem and the proper-flat argument supply distance eight at orders thirteen and fourteen. This replaces the old signature enumeration in the paper. [The paper verifier](paper_check.py) uses the earlier multipliers with the new support bounds, so several lower numerators differ from the historical replay below. It also checks the short-relation bounds without the private-witness estimates.

The [arXiv source archive](fifteen-arxiv.zip) has one top-level amsart source and an anc directory containing the certificate data, Python verifiers, Lean sources and replay instructions. The PDF is distributed separately. From this directory regenerate and test with TeX Live, Python 3.11+ and a fresh output directory.

```sh
set -e
python3 package_preprint.py
mkdir clean-preprint
unzip -q fifteen-arxiv.zip -d clean-preprint
cd clean-preprint
export SOURCE_DATE_EPOCH=1796947200 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode fifteen.tex
done
cd anc
python3 paper_check.py
python3 dimension15/moments.py
```

The published PDF was built directly from a fresh extraction with pdfTeX 1.40.29, TeX Live 2026. The final pass had no warnings or overfull or underfull boxes. All sixteen pages were rendered and inspected. Both Python checks and the optional Lean replay below were run from the extracted files. These are local build and proof checks. No submission to arXiv has been made.

## Earlier proof and historical replay

The starting point was [the public project](https://github.com/nazeeh111/open-mathematics/tree/3b867f2569cab5c52eceacbe90203feff48641af/problems/27-alon-jaeger-tarsi). A separate local December 3 development already excluded rank nine by splitting twenty positions into seven and thirteen. Its two integer certificates replayed. The new proof uses the idea of keeping whole cosets from that development, improves evaluation distance, and independently excludes rank nine by ordinary weights before splitting twenty-two positions. It needs no unpublished rank-nine lemma or certificate.

For a replay from this folder use Python 3.11 or later and a C++17 compiler. The checks do not need a floating-point solver.

```sh
set -e
python3 split_certificate.py
python3 verify_split.py
mkdir -p dimension14/.replay
c++ -O3 -std=c++17 dimension13/forests.cpp -o dimension14/.replay/forests
dimension14/.replay/forests > dimension14/.replay/charts.txt
python3 dimension13/chart_filter.py dimension14/.replay/charts.txt > dimension14/.replay/sig13.json
python3 dimension13/verify13.py dimension13/n13.json dimension14/.replay/sig13.json
python3 dimension14/full_filter.py dimension14/.replay/charts.txt > dimension14/.replay/single.json
python3 dimension14/verify_cross14.py dimension14/cert14-one.json dimension14/.replay/single.json
python3 dimension14/verify_cross14.py dimension15/n15-five.json dimension14/.replay/single.json five
python3 dimension14/verify_cross14.py dimension15/n15-mixed.json dimension14/.replay/single.json mixed
python3 dimension14/check15.py dimension15/feasible_line15.json
python3 dimension15/check_local_caps.py dimension15/feasible_line15.json
python3 dimension15/moments.py
(cd small-covers && for f in arc ten_cover check_private check_short_relations check_six check_terminal seven_cosets check_distance audit_distance; do python3 "$f.py"; done)
python3 dimension14/verify_cross14.py dimension16/n16-8-5.json dimension14/.replay/single.json order16-five
python3 dimension14/verify_cross14.py dimension16/n16-8-6.json dimension14/.replay/single.json order16-six
```

The order-fourteen replay gave the closure sequences 637 → 2 → 2 and 2383 → 1 → 1. The order-fifteen table passes the 354 occupancy checks but fails both covariance tests described [here](dimension15/README.md). The three decisive numerators and their scales are in [the proof](small-covers/distance.md).

Two fresh-context Codex reviews examined the geometric implications and the new arithmetic separately. The [second implementation](small-covers/audit_distance.py) multiplies linear factors for the Krawtchouk coefficients and partitions all 78,125 local words for each of three slopes, obtaining 29 histograms with the same frequencies. It reproduces the three numerators. It also gives a stronger last bound if the origin coset is fixed twice. A separate review checked the order-sixteen reductions and the larger-prime argument. These reviews assume the earlier geometric results. They do not constitute external peer review.

### Earlier Lean 4.19.0 checks

From the lean directory, with this version of lean on PATH, use the following commands.

```sh
export LEAN_PATH=.
python3 emit_fifteen.py | cmp - FifteenWeights.lean
lean -DwarningAsError=true -o FifteenWeights.olean FifteenWeights.lean
lean -DwarningAsError=true -o Fifteen.olean Fifteen.lean
lean -DwarningAsError=true CheckFifteen.lean
```

[The kernel calculation](lean/Fifteen.lean) recomputes the Krawtchouk columns, residuals and bounds. The three equality proofs report no axioms. [Independent callers](lean/CheckFifteen.lean) check the critical inequalities. The [emitter](lean/emit_fifteen.py) imports the signed multipliers and the Python-generated set of histograms as data. Exhaustiveness of that set, the geometry, and the deduction from matrix hypotheses to these finite systems have no end-to-end Lean proof here. These earlier order-sixteen bounds were checked in Python. The source archive includes this Lean replay in anc/lean.

### Earlier literature search

* [Alon and Tarsi](https://web.math.princeton.edu/~nalon/PDFS/Publications/A%20nowhere-zero%20point%20in%20linear%20mappings.pdf) cover nonprime fields. [Nagy and Pach](https://ems.press/journals/jems/articles/14298707) cover primes above 61 except 79. Their [April note](https://arxiv.org/abs/2604.26320) gives a sufficient group-ring conjecture. [Zeng, Liu and Ratnavelu](https://www.preprints.org/manuscript/202608.1194) state the endpoint improvement to Yu’s prime-field bound.
* The [TCSExam problem](https://moonshotai.github.io/TCSExam/tasks/alon-jaeger-tarsi/?filter=open), [Left to Solve proof thread](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping) and [ProofAtlas public discussion](https://www.proofatlas.ai/collaboration/alon-jaeger-tarsi-conjecture/) did not supply a full solution. The [SII MathRSI study](https://github.com/lisresearchgroup/math-rsi/tree/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt) reports results through dimension thirteen, including affine avoidance, and symmetric matrices through 27. Its public account distinguishes the paper and formal scopes.
* Searches for the conjecture name, nowhere-zero mappings, prime-field proofs, dimension fifteen and Lean variants across papers, public discussions and GitHub found no verified prior full resolution or matching dimension-fifteen proof. Search coverage is incomplete. No priority claim is made.
