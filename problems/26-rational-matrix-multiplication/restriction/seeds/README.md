# Rectangular multiplication seeds

Each JSON file is a list of triples of row-major factor vectors
for `trace(A B C)`, with matrix shapes `4×4`, `4×p`, and `p×4`.
Coefficients are integers or exact rational strings. Slot order is the
source order.

- `4x4x5-r61.json` uses Novikov et al.'s AlphaEvolve `decomposition_445`.
  The source stores factors by column. We converted the columns into
  triples and interpreted the integer and half-integer coefficients exactly.
  [Source notebook](https://github.com/google-deepmind/alphaevolve_results/blob/main/mathematical_results.ipynb)
  (blob `1a33a2510b43f87366d564c72b89b02ea989b276`).
- `4x4x5-r62-kauers-moosbauer.json` uses the integral lift from Kauers and
  Moosbauer's flip search. [Original scheme](https://github.com/jakobmoosbauer/flips/blob/main/solutions/445-62-mod0.exp) ·
  [Catalog copy](https://github.com/solven-eu/matmulcatalog/blob/703a136b2aa1aaeb130e30acad681b3e64af660e/src/main/resources/schemes/known/section5/4x4x5-r62-flips_mod0-b82c826.json).
- `4x4x5-r61-perminov-c452.json` uses an integral scheme attributed to
  AlphaEvolve in the Perminov collection. It has ten slots with matrix
  rank triple `(1,1,1)`, compared with nine in the notebook scheme.
  [Original scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/known/alpha_evolve/4x4x5_m61_mod0.json) ·
  [Catalog copy](https://github.com/solven-eu/matmulcatalog/blob/703a136b2aa1aaeb130e30acad681b3e64af660e/src/main/resources/schemes/known/section5/4x4x5-r61-perminov_c452_ZT-efdf6db.json).
- `4x4x5-r61-perminov-serbase.json` uses an integral scheme from
  Perminov's serendipitous base collection. Its multiset of pairwise joint
  row- and column-span dimensions in the 4×4 mode differs from the notebook
  scheme even after exchanging rows and columns by transposition.
  [Original scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/serendipitous_base/4x4x5_m61_ee48672cd8753740a7a2a5c9f8f6b384a76f5884_ZT.json) ·
  [Catalog copy](https://github.com/solven-eu/matmulcatalog/blob/703a136b2aa1aaeb130e30acad681b3e64af660e/src/main/resources/schemes/bud-bases/section5/4x4x5-r61-perminov_serbase_ZT-88d4f4e.json).
- `4x4x6-r73-perminov.json` uses the integral Kauers–Wood scheme from the
  Perminov collection. We read the explicit factors from a pinned catalog
  snapshot. [Original scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/known/meta_flip_graph/446/k0cef5a8da5b948d.m) ·
  [Catalog copy](https://github.com/solven-eu/matmulcatalog/blob/703a136b2aa1aaeb130e30acad681b3e64af660e/src/main/resources/schemes/known/section6/4x4x6-r73-perminov_ZT-5bb1a46.json).
- `4x4x6-r73-stapleton.json` uses Stapleton's integral scheme, also
  distributed by Perminov. [Original scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/known/stapleton/additions_reduced_ZT/4x4x6_m73_cr243_cn601_ZT_reduced.json) ·
  [Catalog copy](https://github.com/solven-eu/matmulcatalog/blob/703a136b2aa1aaeb130e30acad681b3e64af660e/src/main/resources/schemes/known/section6/4x4x6-r73-stapleton_2026-9ad9a8f.json).
- `4x4x6-r73-serbase.json` uses Perminov's rational scheme from the
  serendipitous base collection. [Original scheme](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/serendipitous_base/4x4x6_m73_fb4e63f7bf52c6fe7aa505d4a56215740560ec08_Q.json) ·
  [Catalog copy](https://github.com/solven-eu/matmulcatalog/blob/703a136b2aa1aaeb130e30acad681b3e64af660e/src/main/resources/schemes/bud-bases/section6/4x4x6-r73-perminov_serbase_Q-3cb4683.json).

Run `python3 verify.py` in this directory. The verifier expands each
scheme over the rationals and compares it with the rectangular tensor.
