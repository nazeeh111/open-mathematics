# Five-element matrices of order thirteen

**Bounded theorem.** Every invertible 13-by-13 matrix over F₅ has a nowhere-zero input with nowhere-zero image.

Together with the nonprime-field theorem of Alon and Tarsi and Yu’s prime-field bound n<2^(p−2) for p≥7, this gives AJT for **every finite field of order at least four in every dimension at most thirteen**. For p≥7 the smallest cutoff is 32. [Nonprime fields](https://collaborate.princeton.edu/en/publications/a-nowhere-zero-point-in-linear-mappings/) · [Yu’s bound and its endpoint](https://www.preprints.org/manuscript/202608.1194)

Assume the existence of a least-dimensional counterexample of order thirteen over F₅. The [dimension-twelve theorem](../split-enumerators.md) supplies AJT on all smaller quotients. Write A for any two-basis presentation and B=A⁻¹. In particular, every nonzero word of the graph of A has total weight at least seven by [short-direction descent](../short-directions.md).

## Projections of the active forms

Fix a direction x. Rescale both coordinate systems so all its nonzero input and output entries equal one. Denote their index sets by I,J and their sizes by a,b. Let D=A[J,I] and R=B[I,J]. Each row of D and of R sums to one. Modulo the inactive input forms the a+b active labels are the a unit vectors and the rows of D. Modulo the inactive output forms they are the rows of R and the b unit vectors. Thus these finite matrices record the two affine projections used in the descent.

First take (a,b)=(3,4). Take any two distinct edges on the seven labels and impose equality on both edges. If their differences are independent in the input projection and independent in the output projection, the five components of the forest give five possible forbidden values. Choose a representative from each component. If their sum lies outside the span of the two differences in the output projection, the sum test in the short-direction proof gives a witness. The finite test therefore retains a pair (D,R) only if every forest fails one of these requirements. Dropping the last coordinate identifies affine points with F₅² or F₅³. For the output determinant use as its third vector the sum of the five representatives. This is a difference-space vector since 5=0. Changing representatives changes it by a combination of the two differences.

The computation varies all four rows of D independently among 25 possibilities. Each of the three rows of R has 125 choices. Sorting its rows and retaining the least encoding under permutation of its four columns takes representatives for relabellings. For every such R all possibilities for D remain in the test. All 210 unordered pairs of distinct edges occur. This gives 709 encodings before simultaneous relabelling, representing 637 orbits of (D,R).

## A necessary test under exchanging bases

At an inactive input k put h=A[J,k] and g=B[k,J]. The entries of g sum to zero. If h_i g_i is nonzero at active output i, exchange this output with input k and interchange the two bases. This returns to weights (3,4). Order the new inputs by the three old outputs j≠i. Denote m_j=−g_j/g_i. The new forward rows are R[α,j]+R[α,i]m_j for the three retained labels α and then the row m. The inverse rows are D[j,α]−(h_j/h_i)D[i,α] followed in each row by the entry h_j/h_i. These formulas follow by solving the two exchanged basis equations for the removed forms.

The diagonal of I₄−DR is the sum of the diagonals of h gᵀ over inactive inputs. Therefore whenever its ith entry is nonzero, there must be a k with hᵢgᵢ nonzero. Test for at least one possible successor at that position by the two preceding formulas, using the complete forest-survivor list as possible successors. Only three orbit representatives pass this single test. Their encodings, in the reproducible enumeration, are (0,0,124,375000), (0,124,124,150390) and (124,124,124,195312). Each of the first three numbers encodes the first three coordinates of a row of R in base five, least significant digit first. The fourth encodes successive pairs of independent coordinates of D, first row first.

## Directions of weights two and five

Write the five rows of D as (tᵢ,1−tᵢ), and the two rows of R as u,w. Define the signature to be the two multiplicities of t=0,1 in sorted order, followed by the three multiplicities of t=2,3,4 in sorted order.

A balancing exchange of an active output with an inactive input gives weights (3,4). Run it backwards from any of the three allowed (3,4) configurations. Permute the three input labels and designate their third form as the one leaving that input basis. In the (2,5) presentation this form has normalized forward coefficients (t,1−t). Substitution into the four active rows shows that the five first coefficients are D[i,1]+D[i,3]t for the four old rows, together with t itself. Trying all permutations and all t gives a set S of seven signatures.

If no balancing exchange exists, the five diagonal equations require tᵢuᵢ+(1−tᵢ)wᵢ=1, since all contributions from inactive input positions vanish. Both u and w sum to one. Enumerate the unordered multisets of five triples satisfying these necessities, identifying exchanges of the two input labels. Denote this finite superset of configurations without a balancing exchange by N.

For a member of N whose signature lies outside S, an exchange between any active output and active input with nonzero pivot in both D and R yields another (2,5) presentation. It must belong to N or have signature in S. In a forward block pivoting at (i,j) with entry d, the exchanged row outside its pivot is negated and divided by d; the exchanged column outside its pivot is divided by d. The pivot becomes its reciprocal and other entries undergo ordinary Schur complementation. Apply the same formula to R at (j,i). Every candidate outside S in the finite test has at least one active exchange violating the necessary condition. Therefore S contains the signature of every (2,5) direction of a least counterexample.

## Consequence for counts

Consider a pair of distinct columns of A. Let z count rows where both entries vanish, s,t the two counts with just one column nonzero, and r₁,…,r₄ the counts for the cancellation ratios at the rows with both entries nonzero. The weights of the two endpoints are n−z−s,n−z−t. The four other projective weight-two directions have image weights n−z−rᵢ. Suppose one such weight equals five. The counts s,t give the multiplicities of tᵢ=0,1 in sorted order among the active outputs. Each other overlap class gives one of tᵢ=2,3,4: dividing the first column contribution by the sum of both contributions maps the three remaining noncancelling ratios bijectively to these values. Thus the sorted three remaining ratio counts, appended to the sorted single-column counts, must give a signature in S. This necessary condition applies to both A and its inverse.

Use the symmetrized arrays W,V defined in the dimension-twelve proof. For each side introduce variables P_h for the numbers of unordered column pairs having profile h, averaged over the two presentations giving that symmetrized array. Use A and A⁻¹ on the primal side, and their inverse transposes on the dual side. Profiles may be grouped after sorting the two single-column counts and the four cancellation counts. Each P_h lies in [0,binom(n,2)]. Denote by E_h(j), M_h(j) the multiplicities of weight j in its two endpoints and four mixed directions. For each side Z the additional identities are

$$ (n-1) Z_{1j}=4\sum_h P_h E_h(j),\qquad Z_{2j}=4\sum_h P_h M_h(j). $$

Each column occurs in n−1 pairs and each projective direction represents four nonzero vectors. Discard forbidden profiles only on the primal side. On the dual side one further vanishing used by the certificate is zero counts at the two weight pairs (1,3) and (3,1). For a row r with support of size three, take v spanning the common kernel of the other rows, so r·v≠0. Some two positions j,k in the support have rⱼvⱼ+rₖvₖ≠0, since vanishing of all three pair sums forces all three terms zero in odd characteristic. Impose rⱼxⱼ+rₖxₖ=0. The remaining rows give an invertible map on that hyperplane, and the omitted row is nonzero on torus inputs because only its third term remains. Inversion covers the reversed split.

The integer certificate combines these identities with the earlier split-weight equations and support restrictions. A positive lower bound for W at (13,13) contradicts the absence of a witness. The rational arrays for the unrefined dimension-thirteen relaxation do not satisfy all of the strengthened requirements.

## Exact replay

From this directory run the following with a C++17 compiler and Python 3.8 or later.

```sh
mkdir -p .replay
c++ -O3 -std=c++17 forests.cpp -o .replay/forests
.replay/forests > .replay/charts.txt
python3 chart_filter.py .replay/charts.txt > .replay/signatures.json
python3 verify13.py n13.json .replay/signatures.json
python3 verify14.py .replay/signatures.json
python3 histogram14.py relaxation14.json
```

The forest program produces 709 encodings (SHA-256 `eb6b47516833fa1ec2ee61c4642f7f4b2b3432ba84a893a599e80383ec3a1168` for the text output). The exchange test gives three (3,4) representatives and seven allowed signatures. The exact residual-coefficient calculation gives

$$10^{15}W_{13,13} \ge 62{,}797{,}221{,}495{,}614{,}218{,}792.$$

The lower bound applies under the support constraints of a hypothetical least counterexample. At dimension fourteen the refined linear system has a rational point with zero full-support count. The dimension-fourteen checks verify its row sums, transform equations, support exclusions, column-pair identities and admissible signatures using rational arithmetic. This point also has positive semidefinite column-weight histogram moment matrices and consistent inventories of transposed two-by-two submatrices. The histogram check verifies those stronger properties and the subset-count inequalities by exact rational elimination and enumeration. For two actual presentations with column-weight histograms c and d, the augmented second-moment matrix is the average of (1,c)(1,c)ᵀ and (1,d)(1,d)ᵀ, so it has rank at most two. The exhibited point has strictly positive rational pivots on reduced matrices of sizes nine and eleven. This proves that particular point cannot come from the two presentations. The [dimension-fourteen proof](../dimension14/README.md) adds a uniform-restriction exclusion and completes the matrix case. OpenAI Codex was used to develop the arguments and implementations. Separate Codex reviewers checked the descent, reproduced the chart counts and audited the integer bound. A clean build reproduced the forest enumeration.

## Lean verification scope

The [kernel arithmetic checker](../lean/ThirteenDirect.lean) evaluates the residual sum over the weight cells and the column-pair profiles using the seven signatures produced above. It checks 28 weight rows and 14 profile sums by reduction, then adds those exact equalities. Lean reports that the joined theorem `AJTThirteenKernel.cert13` depends on no axioms. The separate [compiled checker](../lean/ThirteenCertificate.lean) computes the same numerator with `native_decide` and trusts `Lean.ofReduceBool`. The [finite character-sum proof](../lean/TraceShell.lean) and the [graph transform](../lean/GraphTransform.lean) prove the grouped split MacWilliams equality for actual counts for every rectangular five-element matrix and its transpose. The [coefficient bridge](../lean/CoefficientBridge.lean) instantiates that theorem with the certificate’s signed binomial formula through dimension thirteen. Its finite table comparison uses compiled Lean evaluation. The geometric deductions, chart enumeration and final assembly of the matrix theorem remain outside Lean. The earlier [dimensions 10–12 certificate equalities](../lean/SplitCertificate.lean) use kernel reduction with no axioms.

From this directory, after generating the signatures, the following commands regenerate the data and check the supplied proof with Lean 4.19.0.

```sh
python3 ../lean/emit_thirteen.py n13.json .replay/signatures.json | cmp - ../lean/ThirteenWeights.lean
cd ../lean
lean -o TraceShell.olean TraceShell.lean
LEAN_PATH=. lean -DwarningAsError=true -o GraphTransform.olean GraphTransform.lean
lean -o SplitWeights.olean SplitWeights.lean
LEAN_PATH=. lean -o SplitCertificate.olean SplitCertificate.lean
LEAN_PATH=. lean -DwarningAsError=true CoefficientBridge.lean
lean -o ThirteenWeights.olean ThirteenWeights.lean
LEAN_PATH=. lean -DwarningAsError=true ThirteenCertificate.lean
python3 replay_thirteen.py lean ../dimension13/.replay/kernel
```
