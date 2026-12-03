# Rational 4×4 matrix multiplication in at most 47 products

[Five outside products](deformation/slice-budget.md) are necessary relative to the paired span of two generic DPS copies.

[Mixing several 48-product schemes](deformation/mixed-pools.md) gives a lower bound for any finite pool in generic matrix bases. For two DPS copies the proof also identifies every rank-one point in their paired-input span.

[Transformed-dictionary lower bound](width-eight/gauges.md) rules out 47 products for arbitrary channel changes through width eleven for both duplicated seeds.

[Square-input normalization and width-eight search](width-eight/) extends the five-channel minima to arbitrary linear maps on all three inputs.

**Partial result, December 3, 2026.** Every sum of up to seven terms of the 48-product Dumas–Pernet–Sedoglavic scheme in this folder has rational tensor rank equal to the number of terms selected. A 47-product construction that retains at least 41 of these particular rank-one tensors is therefore impossible. Whether an arbitrary 47-product rational construction exists remains open in this investigation.

## Baseline and exact acceptance test

The authors' 48 terms are transcribed in [baseline48.json](baseline48.json), with [source and conventions](baseline48-provenance.md). For each term the three vectors specify the input linear forms and the output matrix, in row-major order. The verifier accepts integers and fraction strings. Its default limit is 47 and it allows zero summands. The 48-term positive control requires an explicit override.

```sh
python3 verify.py baseline48.json --max-terms 48
python3 verify.py candidate.json
```

The baseline passes every one of the 4,096 exact rational comparisons, including the 4,032 zero coefficients. For input matrix units at positions $(i,j)$ and $(k,l)$ the expected output is zero unless $j=k$, in which case its sole unit entry is at $(i,l)$. Bilinearity extends these matrix-unit checks to all rational inputs. The baseline, its accuracy-focused variant, and the later recursive implementation all use 48 products. A search of the problem listings and literature found no verified rational 47-product scheme or lower bound of 48. The supplied LeftToSolve webpage could not be fetched directly on this date; the repository plan and locally cached catalogue statement agree on the target. [Original scheme](https://arxiv.org/abs/2506.13242) · [Accuracy variant](https://arxiv.org/abs/2603.18699) · [Recursive implementation](https://arxiv.org/abs/2609.12027) · [Problem statement](https://lefttosolve.com/p/aist-rank-4x4-matrix-multiplication-char0)

## Lean verification

Lean 4.19.0 checks a general coefficient-to-product theorem and applies it to the concrete 48-term baseline generated from the JSON. The general argument uses the standard Lean axioms. Checking the 4,096 concrete equalities uses `native_decide` and trusts `Lean.ofReduceBool`. The seven-term lower bound is verified by the separate exact computations below. [Lean sources, replay and axiom scope](lean/README.md)

## Proof of the local obstruction

Write the terms as $u_s\otimes v_s\otimes w_s$. All entries have denominators that are powers of two, so we can compute matrix ranks modulo three. A nonzero minor modulo three lifts to a nonzero rational minor. This use of reduction places no denominator restriction on a hypothetical rational replacement.

1. In each cyclic ordering of the factors, all 48 vectors $v_s\otimes w_s$ are independent modulo three. The coefficient matrix of the flattening of any subset is the product of the selected columns $u_s$ and the transpose of the selected paired columns. Thus if its $u_s$ are independent, this flattening already certifies the full term count.
2. To find every possible exception up to size six, enumerate all signed sums of at most three distinct vectors in each mode over the field of three elements. Each dependence with at most six nonzero entries splits into two disjoint equal signed sums of this type. Take the inclusion-minimal supports of collisions, then the minimal unions containing a dependency in every mode. This gives exactly 32 six-element sets and no smaller sets.
3. For each exceptional set, project one factor to three coordinates by an integer matrix. In the other two modes form the block matrix $K=\sum_s [P u_s]_\times\otimes (w_s v_s^{\mathsf T})$, where the first matrix acts by the three-dimensional cross product. A single rank-one tensor contributes matrix rank at most two over the rationals. In the 32 cases the computed ranks modulo three are 11 (four cases) and 12 (28 cases). Hence the rank over the rationals exceeds ten in every case and each tensor requires at least six terms. The original six terms attain this bound.

Run `python3 local_rank.py` and compare with [local-rank.txt](local-rank.txt). The output gives the one-based slots and deterministic projection trial for every exceptional set. Independent review used coordinate vectors for signed sums and ordinary Gaussian elimination, and reproduced the support counts, all 32 Koszul ranks and all 4,096 baseline coefficients. This argument permits arbitrary rational factors in the replacement terms. It requires the complementary terms to stay fixed.

## Extending the proof to seven terms

An incremental elimination over the field of three elements checks all 73,629,072 seven-element subsets. A dependent prefix remains dependent on extension, so the enumeration can discard that mode for its descendants. Exactly 4,240 subsets are dependent in all three modes. For these, the same Koszul construction gives rank 13 in 824 cases and rank 14 in 3,416 cases. Both exceed the upper bound 12 for a sum of six rank-one terms. This proves the seven-term claim. An independent coordinate-array enumeration recovered the identical 4,240 subsets. Using new projections over the field of five elements, the reviewer certified rank 13 for 332 and rank 14 for 3,908.

```sh
c++ -O3 -std=c++17 seven.cpp -o seven.local
python3 seven.py ./seven.local
```

[Enumeration](seven.cpp) · [Koszul checker](seven.py) · [Recorded counts](seven-result.txt) · [Independent replay](review_seven.py)

## Other approaches

- [Rectangular restrictions](restriction/) give exact deletion optima for seven larger published schemes. For each of four 4×4×5 seeds, 52 products survive even the best product-preserving linear embedding fixing the square input. Allowing [full matrix-rank regrouping](restriction/regroup.md) after the embedding gives sharp counts of 52, 52, 52 and 51. A separate [inequivalent square seed](alternative/) was tested directly at 47 terms.
- [Deformations and paired factors](deformation/) bound the number of retained input-product lines at 42, rule out same-slot coefficient mixtures across the Li–Wang–Hu family, and verify simultaneous second-order deformations in ten transverse directions. A separate [cross-slot search](deformation/cross-slots.md) excludes all six-to-five exchanges within the indicated coefficient spaces, including when the other 42 slots vary.
- A rational 47-product scheme cannot retain good reductions on 42 slots of any of five published binary schemes. The remaining five terms may have arbitrary denominators. [Lifting proof, five certificates and recombination search](lifts/)
- A 47-product scheme must introduce new rational factors in all three modes. Keeping the published projective factor dictionary in even one mode forces at least 48 terms, including when dictionary entries may repeat. [Two rank inequalities and exact probe certificate](factor-dictionary.md)
- [Cyclic orbit schemes](cyclic.md) exclude two families built from the 14 natural exterior planes of the trace tensor. A search varying all planes of a 47-term cyclic scheme produced no exact candidate.
- [Exact flip-graph argument](flips.md) explains why a path from this scheme using the specified two-term plus moves, flips and reductions has to reach at least 50 terms before reaching 47.
- The 32 exceptional six-term sets use only 16 distinct slots. Their combined tensor has dimensions $8\times8\times8$. Compressing it to 15 terms would solve the problem. Its normalized slices generate the full matrix algebra in each mode, excluding a direct sum of smaller tensors. The minimum rank of a nonzero rational slice is four in every mode. A 32-start numerical search for 15 terms obtained a minimum residual of about 2.89748. [Structural certificate](core_structure.md) · [Slice-rank proof](core_construct.md) · [Search](core_search.py) · [Residuals](core-search.txt)
- [Recursive Strassen grouping](aggregation.md) reduces one possible construction to a specific smaller tensor. A rank-19 algorithm for that tensor would give 47 products by keeping the four other outer blocks. The established lower bound for that smaller tensor is 18.
- [Alternating least-squares search](search47.py) starts from each of the 48 single deletions and updates all three unrestricted real factor matrices for 300 sweeps. On this run the smallest Frobenius residual was about 1.00000214. No trial yielded a candidate for rational reconstruction. The [48 residuals](search47.txt) are numerical observations. Reproduce with NumPy and `VECLIB_MAXIMUM_THREADS=1 python3 search47.py`.
- The characteristic-two lifting route has a known limitation. Kauers and Moosbauer report failed lifts modulo four for more than 100,000 tested rank-47 decompositions. Other binary decompositions and rational schemes with bad reduction at two remain outside those tests. [Flip Graphs for Matrix Multiplication](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers22i.pdf)

The unresolved alternatives include changing eight or more baseline terms together, constructing a scheme from another starting point, and proving a lower bound that covers all rational decompositions. The search and proof artifacts here were prepared and checked with OpenAI Codex.
