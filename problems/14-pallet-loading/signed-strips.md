# Pallet loading with equal residue signs

[Paper](signed-strips.pdf) · [LaTeX](signed-strips.tex) · [Source archive](signed-strips-arxiv.tar.gz)

## Which counts are decided

Use the normalized wall lengths and the two choices of residues in equation (1) of the manuscript. Each wall count is its number of nonnegative representations by the tile sides, minus one. The paper calls these counts p and q in width, height order for the positive residues and in height, width order for the negative residues. Write N for the area bound rounded down and t for the area left over at N. Both counts must be positive for N tiles to fit.

In particular, when p is two and q is positive there is a sharp decision for either sign. For odd t the largest allowed value is 4q minus one. For even t take the larger of two and the following bound.

* For even q the bound is 6q minus four.
* For odd q it is 6q minus six.

All smaller positive remainders of the given parity in the family work. A four-row pattern raises the area remainder by twelve. Different endings attain the values in between. The 31-line obstruction in Proposition 4.2 explains why the successive gains alternate between four and eight. Theorem 1.1 also gives sharp tests for p equal to one or q equal to one. In the stated positive-count ranges the optimum is N or N minus one.

For p and q at least two the upper bound is (2p − 1 − e)(2q − 1 + e) + 1, where e is the parity of t. The proof accounts for two adjacent row marks whose intervals would otherwise overlap. The constructive lower bound in Theorem 1.2 leaves a gap in general. For example, at p = q = 3 it guarantees every even t through 12 and excludes every even t above 26. The remaining larger-count question and the unrestricted binary problem remain open here.

## Using the reader

Use Python 3.10 or later with assertions enabled. The first five arguments are the pallet width and height, tile width and height, and requested count. For very large integers, prefix binary input with `0b` or hexadecimal input with `0x`. Use `--binary-output` for positions that exceed the interpreter’s decimal conversion limit. An optional zero-based index returns the lower-left point, width and height of that tile in the original units.

~~~sh
python3 -B signed_strip.py 463 404 11 13 1308 --index 1307
python3 -B signed_strip.py 625 556 13 15 1782
python3 -B signed_strip.py 625 556 13 15 1781 --index 1780
python3 -B signed_strip.py 521 856 13 15 2287 --index 2286
python3 -B signed_strip.py 676 1123 15 17 2977
~~~

For the two-by-two counts the first example fits with last tile (309, 391, 11, 13). The second fails at the area bound. One fewer fits on the same board with last tile (612, 541, 13, 15). The last two examples reproduce the introduction. The first of these fits with last tile (208, 841, 13, 15), and the second is impossible.

Outside the proved tests the reader may return inconclusive. Inputs outside the arithmetic family are rejected. Pallet.fits uses True, False or None. The lower-level functions parameters and decide accept counts in physical width and height order for both signs. Only access to a tile inside the complementary child of a larger frame needs diagonal_reader.py and diagonal_template.py from the companion paper.

## Reproducing the proofs

The archive contains one source file, signed-strips.tex. Extract it into an empty directory and run pdfLaTeX with shell escapes disabled three times. The two verbatim environments in Appendix A are executable as separate Python files. They are byte-identical to verify_obstruction.py and verify_patterns.py.

~~~sh
python3 -B verify_obstruction.py
python3 -B verify_patterns.py
python3 -B audit_projection.py
python3 -B audit_period.py
python3 -B verify_strip.py
python3 -B audit_bounds.py
~~~

The obstruction program finds 1,458 descriptions and 16,357 prefix states. The only join of cost at most eight has length congruent to one modulo four and cost eight. A second implementation checks 77,616 footprints, keeps exact costs and verifies the same join. It counts 1, 0, 928, 2,608 and 13,091 states for costs zero through four. The local-order program checks 7,970 seams of the earlier patterns and 486 of the seven-column construction. The argument in Section 5.5 extends the finite check to arbitrary lengths. As an additional check, audit_period.py tests 822,124 relative orders and 20,344 parities across 144 families of seams.

The expanded placement checks cover 558 boards, 216,570 grids, 26,064 literal indices and 71,465 large indices. The bounds audit checks 484 instances excluded by the strict improvement, 188 near the new three-filling-sum threshold, 109,097 literal tile placements and 8,062 comparisons with a separate inversion of that threshold. Run the two additional checks in this directory.

~~~sh
python3 -B audit_frame.py
python3 -B audit_input.py
~~~

The frame audit checks 1,174 frames and 294 tile selections in 98 examples that use them, plus ten large selections. The input audit checks 3,750 boards, 12,138 literal tiles covering 2,545,470 unit cells and 8,280 scaled indices.
