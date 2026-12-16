# Prefix Gram matrices and reciprocal filters for binary Golay pairs

[Preprint](prefix.pdf) · [LaTeX](prefix.tex) · [Self-contained arXiv source](prefix-arxiv.zip) · [Problem](../README.md)

A binary aperiodic pair satisfying $A W^\#=\lambda BW$ at an odd prime, with $\lambda^2=-1$ and $W$ coprime to its reversal, descends by $10,20,26$ or $40$ if the filter has effective degree at most 16. The effective degree is the degree after dividing the exponents of $W$ by their gcd and normalizing the constant to one. There is no limit on the common spacing or the length of the input rows. This extends the [earlier classification through nine](../filter-descent.pdf).

The paper also characterizes the original lag equations by two Gram matrices, recovers primitive filters from consecutive ranks, and gives an exact criterion for lifting to prime powers. For an odd modulus $q>1$ any complete filter equation of degree $d$ on finite nonempty sign rows implies $q^{j-d}\le j!$ for every $j>d$.

## What remains at 170

In either orientation of the second row, let $u$ and $v$ be the degrees of the two reduced quotients of the first row by the common factor, over the fields of five and seventeen elements. Reversal sends $(u,v)$ to $(169-u,169-v)$. In both orientations both effective degrees are at least 17 and $5^{84-u}17^{84-v}\le84!$. In particular at least one ordinary degree reaches 19 in each orientation. This numerical test still permits $(84,84)$ and its reverse. It gives neither a pair nor an exclusion at 170.

## Reproduction

Start in this directory with Python 3.10 or later and the standard library. Use a C++17 compiler for a new traversal. Every verification below uses integer arithmetic. The printed CPU times are diagnostics.

```sh
python3 -B replay.py
python3 -B replay.py --rerun small
python3 -B replay.py --rerun full
```

The first command checks the records, constructs all accepted languages, verifies the lag calculations, and exercises the structural results. It intentionally removes one negative group from a temporary copy and requires rejection by both readers. The second command builds the two searches in a temporary directory and compares every group through degree six. Only the third command redoes all prefix searches, including groups with no positive results. It takes substantially longer. Set `CXX` to override the compiler. The last command compares every independent result against the primary traversal, including the groups beyond the stored secondary records.

* [tree.cpp](tree.cpp) builds the affine space of normalized interior coefficients as it extends binary prefixes, then searches histories of sign columns. [prefixes.txt](records/prefixes.txt) contains 87 degree and prime combinations. Every `group` line gives degree, prime, chosen square root of minus one, visited nodes, nonsingular prefixes, those admitting another column, visited histories, terminating prefixes before testing primitivity, and distinct normalized primitive filters. A `word` line gives degree, prime, shortest length, then the coefficients in increasing order.
* [alternate.cpp](audit/alternate.cpp) independently solves a rational interpolation problem and searches histories of the quotient. See the [derivation](audit/interpolation.md). Each `pade` line gives degree, prime, nonsingular prefixes, extendible prefixes and distinct filters. Each `filter` record has the same payload as a `word` record. [Direct enumeration](records/direct.txt) scans all interior coefficients for both leading signs over 15 small groups. Each `direct` summary counts polynomials, primitive ones and accepted filters.
* [languages.py](languages.py) expands the symmetries and tests every first return on the graph of pending contributions. Each [JSON line](records/words.jsonl) gives the field order, filter, block length, nonzero terms of the Laurent norm as exponent and coefficient, reachable and live state counts, and two representative sign blocks. The other two blocks are their negatives.
* [verify.py](audit/verify.py) independently reconstructs the languages using quotient states and compares all recorded entries by integer polynomial multiplication. [distance.py](audit/distance.py) verifies that every edge on a first return increases distance until termination and counts all paths. In a separate small control it solves the prefix equations directly by elimination.
* [matrix_check.py](audit/matrix_check.py), [split_check.py](audit/split_check.py), [lifting.py](audit/lifting.py) and [series.py](audit/series.py) test the structural claims. They include comparisons against direct aperiodic correlations, all 15,624 unit series over the field of five elements through width six, all 380 normalized binary rank plateaus in those widths with brute-force lifting modulo 25, and actual Golay pairs at 10, 20, 26, 40 and 100. The length-100 example has reciprocal defect 45 in both orientations, so neither primitive filter lifts to modulus 25.

### Coverage of the recorded runs

The primary traversal completed every group through degree 16. It found 6,422,957,866 nonsingular prefixes, 1,039,149,649 one-step extensions, 1,725 terminating prefixes before primitivity and 159 distinct normalized primitive filters. There are 408 filters after symmetry expansion, including 52 dilations. For all 356 filters of spacing one the programs agree on 739,972 reachable states, 29,668 live states, 1,424 first returns and all the norm polynomials.

The [independent Padé records](records/pade.txt) agree on all 71 groups through degree 14, plus degree 15 at 5 and 17. These 73 groups have 816,003,998 nonsingular and 235,704,854 extendible prefixes. Completeness elsewhere still uses the primary search. Replaying only the positive languages cannot detect an unreported filter.

## Lean 4

Use Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). With the compiled dependencies on `LEAN_PATH`, run from this directory

```sh
set -e
export LEAN_PATH=".:$LEAN_PATH"
for f in UniquePrefix GramCone Vanish IntegralStep IntegralDet BinaryRows BinaryMass BinaryReduced FactorialBound Repetition Simultaneous
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
```

The files work in `PrefixBound`. [UniquePrefix](UniquePrefix.lean) proves uniqueness on a normalized prefix over a field of characteristic different from two. [GramCone](GramCone.lean) and [Vanish](Vanish.lean) remove the trailing rows by unit triangular operations over a commutative ring. [IntegralStep](IntegralStep.lean) and [IntegralDet](IntegralDet.lean) give the determinant bounds. [BinaryRows](BinaryRows.lean), [BinaryMass](BinaryMass.lean) and [BinaryReduced](BinaryReduced.lean) supply the binary hypotheses and divisibilities. [FactorialBound](FactorialBound.lean) and [Repetition](Repetition.lean) prove the bound for every prefix starting with the original finite sign polynomials and a normalized complete filter equation. [Simultaneous](Simultaneous.lean) combines two coprime moduli on the same signs, checks the numerical prime cutoffs and proves the joint degree exclusions from the two filter equations.

All eleven modules compile with warnings as errors. The printed axiom dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. These statements do not subsume the reversal characterization, rank converse, Smith lifting criterion, passage from Golay pairs to primitive factors, native computations or the sign-language descent.

## Publication and contributions

Extract the source archive in an empty directory. Run `pdflatex -no-shell-escape -halt-on-error prefix.tex` three times. The bibliography is included in the source. The PDF was built from the extracted file. All 16 rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, selected and directed the investigation and specified its verification and publication requirements. OpenAI Codex derived the results, formalized the indicated statements, implemented and ran the searches, and prepared the manuscript. Two separate Codex reviews examined the mathematical steps and supplied the independent interpolation, graph and lifting checks. The second review prompted a clarification about the languages, which contain finite sign words of unbounded lengths.
