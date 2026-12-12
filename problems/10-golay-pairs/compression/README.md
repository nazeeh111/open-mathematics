# Compression and residue restrictions

[First preprint](compression.pdf) · [LaTeX source](compression.tex) · [Source-only arXiv package](compression-arxiv.zip)

The [second paper](#equal-differences-in-binary-golay-agreement-sets) treats arbitrary labels and contains a separate computational proof.

Let $S$ be the positions at which two binary sequences of length $2m$ agree. Throughout, the combined **aperiodic** autocorrelation vanishes at every positive lag. Negating or reversing the second row preserves the problem, so the results also apply to those choices of agreement.

## What follows from the lag equations

- **Theorem 1.1.** Reading the sites of $S$ in increasing order preserves equality of differences exactly when all runs of agreement and disagreement have the same length. In this case one obtains a pair at length $m$. The descent for equal blocks is due to [Borwein and Ferguson, Theorem 5.1](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). This paper proves the converse for compression that groups whole lag equations in the original order.
- **Lemma 3.1 and Theorem 3.2.** Reducing a two-column polynomial matrix gives a necessary ideal condition on a common binary support. When at least two interval rows project bijectively onto a single interval by $(i,j)\mapsto ai+j$, the support polynomial and its reciprocal have a common factor of positive span in the row variable.
- **Theorems 5.1 and 5.2.** For odd $3\le d\le m$, the set $S$ cannot fit into $(d+1)/2$ consecutive residues modulo $d$, except at $(m,d)=(5,3)$. The paper includes the earlier [odd half-length argument modulo three](../residue-three.md). Corollary 5.5 describes the extension to $m<d<2m-1$.
- **Theorems 6.1 and 7.1.** At least four residue classes modulo five occur for $m\ge5$. For odd $m\ge7$, no four-term progression of nonzero step modulo seven contains $S$.

These are unconditional necessary conditions. They do not classify all agreement sets or settle the general length conjecture.

## Reproduce the controls

Run from `problems/10-golay-pairs` with Python 3 and assertions enabled. The proofs in this paper do not rely on large searches.

~~~sh
set -eu
mkdir -p .run
python3 compression/check.py > .run/controls.txt
cmp compression/controls.txt .run/controls.txt
python3 compression/residue_checks.py
python3 compression/determinant_checks.py
~~~

`check.py` compares the order criterion with the run description on every normalized mirror mask through length 32. It independently finds all 474 ordered complementary pairs through even length 16 with both first signs positive. For each pair it checks the original lags, scans cyclic intervals for both colors, and rechecks the shortened pair when applicable.

`residue_checks.py` generates 7,000 nondivisor supports from the physical positions. It tests polynomial gcds by primitive pseudo-division, including 434 cases with an empty first row. Among the 3,672 odd half-length cases exactly two pass the linear partition test, both at length ten.

`determinant_checks.py` forms each Sylvester matrix from the occupied sites. Expansion by subsets checks 1,528 quadratic and 418 cubic cases against the stated formulas. It also checks the four-lag certificate at $m=13$ directly. The lags $3,6,12,18$ give $6,1,5,1$ edges, respectively, and every vertex has degree two.

The arguments were also reviewed in separate fresh Codex contexts. The checks addressed the determinant reduction, nondivisor geometry, the two resultant arguments and their endpoint cases. The proof explicitly translates the array when its first row is empty. This is computational and mathematical review, with no claim of external peer review.

## Formal scope

The checks used Lean 4.19.0. The order descent uses only the Lean distribution and the existing imports here. In a fresh checkout, from the problem directory run

~~~sh
(
  set -eu
  cd lean
  export LEAN_PATH=.
  for f in Golay Mirror SelectorIdentity FromGolay SignParity Central136 SupportCompression
  do
    lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
  done
)
~~~

[SupportCompression.lean](../lean/SupportCompression.lean) starts from the integer binary and lag predicates and an increasing placement covering the agreement set that reflects equality of differences. It proves existence of the shorter binary pair and includes the regular placements at 164 and their reversed versions.

For the following two files use a checkout of [mathlib at `c44e0c8`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) with its dependencies built, for example with `lake exe cache get` in that checkout. Set `MATHLIB` to the absolute path to that checkout and run from the problem directory.

~~~sh
set -eu
base="$PWD/compression"
(
  cd "$MATHLIB"
  for f in ArrayLifting ColumnReduction
  do
    lake env lean -j1 -s 65536 -DwarningAsError=true "$base/$f.lean"
  done
)
~~~

[ColumnReduction.lean](ColumnReduction.lean) proves the determinant argument for a surjection onto a Euclidean domain with nonzero principal kernel. Given relatively prime reduced polynomials and the degree bounds, it removes all powers of the kernel generator from the determinant. [ArrayLifting.lean](ArrayLifting.lean) proves the algebraic implications for the row congruences and ideal saturation in Section 8.

The printed axiom checks use subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no proof holes or added problem-specific axioms. The run geometry, concrete Laurent ring specializations, passage to the arrays, residue theorems and finite controls remain outside these formal proofs.

## Manuscript

The article uses `amsart`. Extract `compression-arxiv.zip` into an empty directory and run `pdflatex -no-shell-escape -halt-on-error compression.tex` three times there. The bibliography is embedded. The archived TeX source matches the tracked source. The PDF was built directly from that package with TeX Live 2026 and all 20 pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, selected and directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the proofs, wrote and ran the checks, and drafted the paper.

## Equal differences in binary Golay agreement sets

[Second preprint](rounding.pdf) · [LaTeX](rounding.tex) · [Source-only arXiv package](rounding-arxiv.zip)

Call a label on the agreement sites *affine* if it has the form $a s+b$. A Freiman homomorphism here is a label for which equal differences of sites imply equal differences of labels. The results apply also to the agreement sites after reversing a row.

* Proposition 2.1 and Theorem 3.1 describe every nonaffine possibility without a sign assumption. The run boundaries come from rounding multiples of a rational slope. Corollary 3.2 counts the resulting normalized mirror masks exactly.
* Theorem 5.2 extends the result on increasing order to **every** ordering when the length is four times an odd integer. A bijection to a consecutive interval preserving equal differences forces all runs to have the same length.
* At odd half-length $m>1$, each odd divisor $d>1$ of $m$ forbids containment in $(d+1)/2$ terms of an arithmetic progression with step coprime to $d$ modulo $d$. Theorem 6.1 also excludes five-term progressions modulo nine for odd $m\ge9$. This bounds the number of masks to consider for nonaffine labels by $O(2^{m/11})$ for odd $m$.
* Theorem 1.1 leaves only $m=5$ among odd half-lengths through 255 for a binary Golay pair with a nonaffine label. The paper gives an example. A pair at length 170 would have only affine labels. The theorem does not decide existence at 170.

### Computational proof and checks

Use Python 3.10 or later with assertions enabled. Run from the problem directory. The first two commands directly check the small mirror sets and the modulo-nine determinants. The next two validate stored records, recomputing the parameter counts and the column test totals and checking the hashes and control cases.

~~~sh
set -eu
python3 compression/rounding.py
python3 compression/nine_checks.py
python3 compression/replay_rounding.py
python3 compression/replay.py
~~~

The [arithmetic progression receipt](certified/rounding.json) records two independent traversals. After the theoretical exclusions the domain comprises 224,260,373 masks at 32 half-lengths. Both implementations count 75,206,050 after the first projection. Each leaves zero after its own final test. The [run-list receipt](certified/counts.json) compares two further traversals at odd half-lengths through 125. Complete reproduction of the zero counts requires running the native programs. Use distinct empty locations and a C++17 compiler with unsigned 128-bit integer support.

~~~sh
set -eu
mkdir -p .run
work=$(mktemp -d .run/verification.XXXXXX)
python3 compression/replay_rounding.py --rebuild "$work/parameters" --jobs 4
python3 compression/replay.py --rebuild "$work/runs"
~~~

[classes.cpp](classes.cpp) constructs occupied residue classes, checks reciprocal gcds at multiple projections, and solves the binary lag-incidence equations directly. [rounded.cpp](rounded.cpp) rounds boundaries, checks consistency between projected polynomial inverses and tests divisibility at the original positions. [extension.cpp](extension.cpp) uses each enumerator at 233 and 241 with the additional modulus-nine exclusion. For the earlier range, $d=9$ is actually tested. The stage counts for the intermediate projections need not coincide. Both methods run additional controls without arithmetic omissions at $m=5,9,\ldots,41$. Each finds exactly the two choices at $m=5$.

[sweep.cpp](sweep.cpp) instead grows the runs by controlling weights of odd windows. [check_sweep.cpp](check_sweep.cpp) builds a table mapping differences of sites to differences of run numbers. The last section of the second paper justifies the shared omission in these two checks. In small cases [rounding.py](rounding.py) tests all 131,070 normalized mirror masks from $m=2$ through $17$, independently of the large scans. [nine_checks.py](nine_checks.py) checks 500 Sylvester determinants and the last four valuations by direct polynomial arithmetic.

### Lean and independent review

Use the same mathlib checkout as above. From the problem directory run

~~~sh
set -eu
base="$PWD/compression"
(
  cd "$MATHLIB"
  paths=$(lake env printenv LEAN_PATH)
  export LEAN_PATH="$base:$paths"
  for f in ArrayLifting RoundedBoundaries GraphSymmetry
  do
    lean -j1 -s 65536 -DwarningAsError=true --root="$base" -o "$base/$f.olean" "$base/$f.lean"
  done
)
~~~

[RoundedBoundaries.lean](RoundedBoundaries.lean) proves both directions of the equivalence of the odd-window condition and the scaled rounding inequalities. It includes the choice of an extremal bound, the induction over constraints, and the one-sided endpoint. [GraphSymmetry.lean](GraphSymmetry.lean) checks the polynomial implication in Lemma 5.1, deriving coprimality on the projection and lifting the relation at all powers of the projection ideal. It uses the stated polynomial and degree hypotheses. The reductions to these hypotheses, the counting and residue arguments, and the native searches remain outside Lean. The checks report only standard Lean axioms.

Separate fresh-context reviews addressed the geometric proof, the arbitrary-order lemma, the valuations and the enumeration bounds. Review identified the unit root in Case IV, which the proof now counts explicitly. The cases $m\equiv\pm3\pmod9$ are removed by the prime restriction before the local calculations. The independent domain count was obtained before comparing the search outputs. These are internal checks. The papers have not been peer reviewed.

Extract the source ZIP into an empty directory and run `pdflatex -no-shell-escape -halt-on-error rounding.tex` three times. The package contains the tracked source with its bibliography. The 15-page PDF was compiled directly from it and each page was inspected. Nazeeh Abdul-Hadi selected the problem, developed the research framework, directed the work and specified the verification and publication requirements. OpenAI Codex developed the proofs, ran the calculations, prepared the Lean files and drafted the second paper.
