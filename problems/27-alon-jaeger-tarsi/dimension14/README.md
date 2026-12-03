# Nowhere-zero points in dimension fourteen

**Theorem.** Every invertible 14-by-14 matrix over F₅ has a nowhere-zero input with nowhere-zero image. Together with [the preceding dimensions](../dimension13/README.md), Alon and Tarsi's nonprime-field theorem and Yu's bound for primes at least seven, this establishes the statement over every eligible finite field in every dimension through fourteen. The unrestricted conjecture remains open in this investigation. [Nonprime-field theorem](https://collaborate.princeton.edu/en/publications/a-nowhere-zero-point-in-linear-mappings/) · [Prime-field bounds](https://www.preprints.org/manuscript/202608.1194)

Assume a counterexample of order fourteen. By the previous result it has least dimension. All changes of complementary bases preserve the same set of nonvanishing requirements. In each presentation write A for the map and B for its inverse. The graph code has minimum weight at least seven and its dual has minimum weight at least five. [Short-direction proof](../short-directions.md) · [Dual support exclusions](../dimension13/README.md)

## Why the old counting constraints admit spurious solutions

Six labels of rank four would form a uniform restriction: any four are independent. A change of complementary bases splits the six labels into two triples. Quotient by the plane common to the two triple spans. Both triples become single nonzero directions, so a solution in the smaller dimension lifts. The [uniform-restriction proof](geometry.md) justifies the change of bases and gives the same argument for U_{r,2r−2} in every odd characteristic. Thus no two independent dual words are supported on six or fewer positions. For any two columns in a dual presentation, their combined output support has at least five positions, since their graph words already use two inputs. This excludes a profile in the earlier dimension-fourteen relaxation.

## Checking exchanges at every eligible position

We use the normalized projections D=A[J,I] and R=B[I,J] for an input direction with active input and output sets I,J. Each row sums to one. The [two-edge forest test](../dimension13/README.md) leaves 709 encodings, or 637 orbits, when the weights are (3,4). Here more information is needed from each exchange.

For every inactive input k put h=A[J,k] and g=B[k,J]. If hᵢgᵢ is nonzero, exchange k with active output i and reverse the two bases. Write mⱼ=−gⱼ/gᵢ for j≠i. In the successor the three input labels are the remaining old outputs. The forward rows in those coordinates are R[α,j]+R[α,i]mⱼ for each of the three old active inputs α, followed by m. The inverse rows have entries D[j,α]−(hⱼ/hᵢ)D[i,α], followed by hⱼ/hᵢ. These follow by solving the original forward and inverse basis equations at the exchanged positions. Thus a compatible successor fixes the two projective directions h,g when i is given.

For every representative the algorithm reconstructs all compatible successors within the forest list. A direction pair is eligible only if a successor exists at **each** overlapping position i. Furthermore
$$
 I_4-DR=\sum_{k\notin I} h g^T .
$$
Each outer product with disjoint supports has zero diagonal and all row sums zero, since the inactive input vanishes on the chosen direction and hence the entries of g sum to zero. Include in the candidate span every matrix eᵢ(eⱼ−eₗ)ᵀ for i,j,l distinct. These span all matrices having zero diagonal and row sums zero, so include every possible disjoint-support contribution. For overlapping products add the outer products of the eligible directions. Scalar multiples are accounted for by taking the span. Discard a chart if this span excludes I₄−DR. On the next pass require successors among those still retained. This is a necessary-condition iteration and stabilizes at two orbits.

| Orbit | Four rows of D | Three rows of R |
| --- | --- | --- |
| A | (2,2,2) four times | (4,4,4,4) three times |
| B | (0,0,1) three times, then (4,4,3) | (0,0,0,1) twice, then (4,4,4,4) |

For weights (2,5), encode each active output by a triple (tᵢ,uᵢ,wᵢ), where its two forward entries are (tᵢ,1−tᵢ) and u,w are the two inverse rows. If no active output can exchange with an inactive input, the five diagonal identities require tᵢuᵢ+(1−tᵢ)wᵢ=1. Enumerate these triples with both inverse row sums one.

Otherwise reverse a balancing exchange from one of the two surviving (3,4) orbits. Relabel to designate the third input as the moved form. For each t,u,w in F₅ the five predecessor triples are
$$
 (D_{i1}+tD_{i3},\ R_{1i}-uR_{3i},\ R_{2i}-wR_{3i})\quad (1\le i\le4),\qquad (t,u,w).
$$
The first entry substitutes the moved form's two old input coefficients. The other two eliminate the inactive output from the inverse basis equations. At the exchanged inactive coordinate the projective outer-product directions in the predecessor are (D[:,3],1) and (−R[3,:],1). The algorithm transports these directions under every relabelling to the representative, including ties, and both input orders. The diagonal of I₅−DR must lie in the span of the diagonals of such products. The disjoint-support products contribute zero there.

This leaves 2,383 configurations in the combined test. A pivot between two active labels with DᵢⱼRⱼᵢ nonzero must again be in the list. To compute it solve the pivot row for the exchanged coordinate and substitute in the other rows, and do the same to R with the transposed pivot position. One orbit survives. Up to relabelling its triples are (0,0,4) four times and (4,1,0) once. Thus a weight-two primal input producing a weight-five output has four output positions depending on just one of its two active inputs, all of the same orientation. The other position depends on both.

## The integer contradiction

Use the symmetric weight arrays W,V, the two sets of shell margins, the upper triangular split MacWilliams transform, and the column-pair equations established in the [preceding proof](../dimension13/README.md). A profile h=(z,s,t,r₁,r₂,r₃,r₄) counts zero, one-sided and four mixed cancellation classes for a pair of columns. It has endpoint weights 14−z−s,14−z−t and mixed weights 14−z−rᵢ. Sort (s,t) and the four r's separately. The unique orbit above requires that whenever a primal mixed weight equals five, the single-column counts and the other three cancellation counts give (0,4,0,0,1). The dual must satisfy 14−z≥5 by the six-label exclusion.

There is one more set of equations. Classify each 2-by-2 submatrix by its sorted row weights, sorted column weights and whether its determinant is nonzero. For a fixed pair of columns its profile determines the class counts. Choose two of the seven row classes, with multiplicity hᵢhⱼ or binom(hᵢ,2). For the determinant only parallelism of the two projective rows matters, so sorting the cancellation multiplicities does not affect these counts. Summing over all unordered column pairs counts every 2-by-2 submatrix exactly once. Transposition interchanges its row and column weights and preserves determinant nonvanishing. The primal averages refer to A and its inverse, and the dual averages to their transposes in reverse order. Their eight class counts must therefore agree after transposition.

Take the [integer multipliers](cert14-one.json) for the 214 equations. At scale s=10¹⁵ subtract their linear combination from sW₁₄,₁₄. For each free table cell use the bounds zero and the smaller shell size. For each allowed profile variable use zero and 91, the number of column pairs. Proved zero cells, forbidden profiles and the origin have fixed values. The [checker](verify_cross14.py) computes a lower bound term by term, using the upper bound when a residual coefficient is negative. With 2,206 profiles per orientation it gives
$$
 10^{15} W_{14,14}\ \ge\ 34{,}238{,}578{,}361{,}593{,}903{,}936>0.
$$
This contradicts zero full-support words in the hypothetical counterexample. The quantitative bound uses its support restrictions; the universal conclusion is existence.

## Exact replay

From this folder, with a C++17 compiler and Python 3.11 or later:

```sh
mkdir -p .replay
c++ -O3 -std=c++17 ../dimension13/forests.cpp -o .replay/forests
.replay/forests > .replay/charts.txt
python3 full_filter.py .replay/charts.txt > .replay/single.json
python3 verify_cross14.py cert14-one.json .replay/single.json
python3 check15.py feasible_cross15.json --basic
```

The two closure sequences are 637 → 2 → 2 and 2383 → 1 → 1. A separate checker reconstructed the Krawtchouk coefficients by polynomial multiplication and directly enumerated all 91 two-row choices per column-pair profile. It reproduced the same integer numerator. OpenAI Codex was used for the arguments, implementations and independent reviews. The [intermediate circuit-count result](circuit-count.md) records a separate implication of the constraints and a diagnostic integer relaxation point.


## Boundary of the argument

In dimension fifteen the same split equations, profile restrictions, six-label exclusion and transposition identities admit rational arrays with zero full-support count. The [rational table](feasible_cross15.json) and [independent exact check](check15.py) give a boundary for this relaxation. Its status concerns the linear constraints; no invertible matrix realizing it is known here.

## Lean 4.19 replay

From the sibling `lean` directory, build `SplitWeights`, `SplitCertificate`, `TraceShell` and `GraphTransform` in that order with `LEAN_PATH=. lean -o Name.olean Name.lean` for each module. Then run:

```sh
python3 emit_fourteen.py ../dimension14/cert14-one.json | cmp - FourteenWeights.lean
LEAN_PATH=. python3 replay_fourteen.py lean ../dimension14/.replay/kernel 2
LEAN_PATH=. lean -o FourteenTable.olean FourteenTable.lean
LEAN_PATH=. lean -DwarningAsError=true FourteenTransform.lean
lean -DwarningAsError=true FourteenBlockTypes.lean
```

The 45 arithmetic equalities join into `AJTFourteen.cert14` using kernel reduction with no axioms. The matrix transform and the classification of all 625 two-by-two blocks have separate Lean proofs. The geometric reductions, the chart exhaustion and the deduction of the final matrix theorem from these pieces remain outside the Lean proof.
