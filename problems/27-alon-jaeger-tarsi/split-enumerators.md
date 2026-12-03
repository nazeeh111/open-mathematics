# Nowhere-zero vectors over the five-element field through dimension twelve

**Bounded theorem.** For every invertible matrix of order at most twelve over F₅, there is a vector such that both it and its image have full support.

The result for orders up to eight follows from Theorem 1.1 of [Zeng, Liu and Ratnavelu](https://www.preprints.org/manuscript/202608.1194). The TCSExam authors report a Lean-verified proof through order nine. Their Appendix F.3 uses a pair of split weight enumerators and inequalities for pairs of columns. Here the short-direction descent gives enough vanishing entries that row sums and the split MacWilliams identity alone yield the contradictions. [TCSExam, Appendix F.3](https://moonshotai.github.io/TCSExam/paper/tcsexam.pdf#page=45)

Assume a counterexample of least dimension n ≤ 12 exists. All changes of basis presentation and inversion used below preserve the same feasibility question. In particular, for the graph code C={(x,Ax)}, the [short-direction argument](short-directions.md) rules out every nonzero word of total weight at most six.

**Restrictions on the dual.** The dual code consists of pairs (−Aᵀy,y), each specifying a linear dependence between coordinate forms and output forms. The following splits of support are impossible in a least-dimensional counterexample.

* A (1,1) dependence gives a singleton row of some presentation. Let j be the input coordinate supporting it. The remaining output rows have a common kernel spanned by v with v_j nonzero. Choose another coordinate k and restrict x_j=t x_k, where t is nonzero and v_j≠t v_k. Deleting x_j and the singleton row leaves an invertible map in dimension n−1. Any witness there lifts, because the omitted row evaluates to a nonzero multiple of x_k.
* For a (2,1) dependence take its row a x_j+b x_k. Impose x_k=t x_j. The line spanned by v in the common kernel of the remaining outputs satisfies a v_j+b v_k≠0. Avoid the at most two scalars t that put this line in the hyperplane or make a+b t=0. The induced invertible map again supplies a witness. Inversion covers (1,2).
* In split (2,2) the same nonzero form is a combination of two input forms and of two output forms, with both coefficients nonzero on each side. Set it equal to zero. Each side now identifies one coordinate with a nonzero multiple of the other. Deleting one redundant coordinate on each side produces a torus-preserving isomorphism to the two sides of an invertible map in dimension n−1.

**The counting identities.** For a linear code D in two labelled blocks of length n, let N(D)ᵢⱼ count words with weights i and j in those blocks. Use W=(N(C)+N(C)ᵀ)/2 and V=(N(C⊥)+N(C⊥)ᵀ)/2, so both arrays are symmetric. Swapping the two blocks commutes with orthogonal complementation. All four projections of C and C⊥ onto an entire block are bijections. Consequently row i in each symmetrized array sums to Bᵢ=binom(n,i)4ⁱ, entries (0,j) equal the Kronecker delta at j=0, and entry (i,j) lies between zero and min(Bᵢ,Bⱼ). In particular Wₙₙ is the original number of witnesses.

Define Kᵢ(a) as the coefficient of zⁱ in (1−z)ᵃ(1+4z)ⁿ⁻ᵃ. The split MacWilliams identity reads

$$5^n V_{ij}=\sum_{a,b=0}^n K_i(a)K_j(b)W_{ab}.$$

For completeness sum a nontrivial additive character of F₅ applied to the dot product of a candidate dual word with each word of C. The sum is 5ⁿ on C⊥ and zero elsewhere by character orthogonality. Summing the candidate dual words of fixed block weights produces Kᵢ(a)Kⱼ(b) for each graph word of block weights a,b: at a nonzero coordinate the sum over nonzero dual symbols is −1, and at a zero coordinate it is 4. This proves the identity before symmetrization and then by linearity afterwards.

**Self-contained induction.** For n ≤ 5 the direction given by a coordinate unit vector has respective weights 1 and at most 5, already excluded. For each remaining n=6,…,12 impose Wₙₙ=0 and the proved zero cells, and move fixed entries to the right of the row-sum and transform equations. The [integer multipliers](split_multipliers.json) take a linear combination whose coefficients on every free variable are nonnegative, with a strictly negative right-hand side. [Replay all seven exact contradictions](split_certificate.py). This proves the bounded theorem independently of the earlier dimension-nine certificate.

**Independent numerical certificate for dimensions 10–12.** Treat one entry per unordered pair i≤j in each array as a variable z. Let Ez=b list both sets of row sums followed by the upper triangle of the displayed transform, with V on the positive side. Let c select Wₙₙ. At scale s=10¹⁵ the supplied multipliers y give the identity

$$s W_{nn}= y^T b+(s c-E^T y)^T z.$$

For each residual coefficient use the exact entry when i=0 or a proved vanishing applies. Otherwise use zero as the lower entry bound and min(Bᵢ,Bⱼ) as the upper entry bound. For a negative coefficient use the upper bound. The [standard-library verifier](verify_split.py) reconstructs E,b and permits only the zeros proved above. The integer lower bounds for s Wₙₙ are as follows.

| Dimension | Lower bound multiplied by 10¹⁵ |
| ---: | ---: |
| 10 | 63,613,124,150,764,309,696 |
| 11 | 122,370,440,795,809,133,224 |
| 12 | 19,880,923,974,008,550,208 |

All three are positive, contradicting zero witnesses. The [Lean 4.19 checker](lean/SplitCertificate.lean) evaluates all three lower numerators by kernel reduction (`rfl`). Its generic inequality covers rational entries using a common positive denominator. The connection from matrices to this numerical system is the mathematical argument above. These numerical lower bounds use the support restrictions of a hypothetical least counterexample. The universal conclusion is existence. [Integer multipliers](certificates/)

**Scope.** At dimension thirteen the same margins, MacWilliams transform, nonnegativity and support exclusions admit rational arrays with W₁₃,₁₃=0. A [rational feasibility certificate](certificates/relaxation-13.json) and its [exact verifier](verify_relaxation.py) establish the limitation of this relaxation. The [additional column-pair constraints](dimension13/README.md) exclude a counterexample in dimension thirteen. The split-only argument leaves the dimension bounds for the other unsettled primes unchanged. The bounded theorem and its certificate calculations were developed using OpenAI Codex. The TCSExam formal proof of the earlier range is credited to its authors' reported GPT-6 Astra submission and independent verification.
