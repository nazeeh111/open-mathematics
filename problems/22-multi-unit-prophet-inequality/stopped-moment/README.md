# A sharper uniform adjacent-horizon bound

**Correction, 31 December 2026.** The historical second rectangle program read part of its left extension before filling it. Use the [corrected archive](../horizon-comparison/arxiv.tar.gz) for a new replay. The [exact counterexample to the old local calculation](../horizon-comparison/correction.md) explains the error. Recomputing the stronger proof changed 323 upper bounds and preserved its conclusion. The first program is unaffected. The earlier files and records below are retained for comparison.

[Preprint](moment.pdf) · [LaTeX](moment.tex) · [arXiv package](arxiv.tar.gz) · [Verification and contributions](review.md)

For $1\le k\le T$, write $v_{k,T}$ for the infimum, over known nonnegative i.i.d. laws of positive finite mean, of the optimal online $k$-selection reward divided by the expected top-$k$ sum. Each infimum is taken separately. Put $N=T+1$, $M=N-k$, $D=\sqrt{kM/N}$, $d=D/M$, $e=D/k$ and $\delta=23/20000$.

**Theorem 1.2.** At every capacity and horizon,

$$
v_{k,T}-v_{k,T+1}>\frac{\delta}{T}\sqrt{\frac{k}{(T+1)(T+1-k)}}.
$$

Writing $\beta_k=\inf_{j\ge k}v_{k,j}$ gives $v_{k,T}\downarrow\beta_k$ and

$$
v_{k,T}>\beta_k+\frac{2\delta\sqrt{k}}{T(1+\sqrt{1-k/(T+1)})}.
$$

The coefficient in the first display improves the [earlier uniform estimate](../monotonicity/) by 15%. This is a computer-assisted theorem. Its mathematical proof uses both bounds for the cost of deleting one observation in that paper, with a separate estimate on each part of the parameter range.

## New ingredients

**Theorem 1.1.** For both budgets at least four,

$$
k(1-v_{k,N})>D(0.15265+0.1175e-0.015e^2-0.1de-0.103d^2).
$$

A fourth-degree polynomial gives a telescoping upper bound on each stopped binomial sum. The last denominator in the continued fraction is fixed at 2. The [rational test](anc/edges.py) shows where the unmodified recurrence gives the wrong inequality. [Two-variable arithmetic](anc/affine.py) and an independent [mean-value argument](anc/derivative.py) each verify the continuous comparison.

**Proposition 6.1.** The same calibrated policy tree at the longer infimum gives two inequalities for every shorter law. The supporting lines in the dual use one conditional probability at each incoming history shared by both continuations. This proves a uniform transfer that also allows independent private randomness. The [product-law statement](../monotonicity/lean/Prophet58/DualProduct.lean) has the quantifier over trees before the quantifiers over laws and seed spaces.

The [Lean statements](anc/Check.lean) include Theorem 1.1 and Proposition 6.1. For Theorem 1.2, the general deletion-cost estimates of Lemma 6.2 are justified by the mathematical argument and the two integer implementations. The [verification record](review.md) identifies each computation.

## Reproduction

Use Python 3.8 or later with its standard library. Run from this directory.

```sh
python3 -I -B anc/affine.py
python3 -I -B anc/derivative.py
python3 -I -B anc/edges.py
python3 -I -B audit/combine.py
python3 -I -B audit/laws.py ../ordered-cuts/finite-search
python3 -I -B ../monotonicity/audit/cell.py
python3 -I -B audit/package.py /path/to/new-archive.tar.gz
```

The [builder](audit/package.py) verifies a [manifest of the imported Lean project](audit/lean.sha256) and a [second manifest](anc/costs.sha256) for the earlier numerical checks. Extract the [archive](arxiv.tar.gz) into an empty directory. With Lean 4.19.0, pinned Mathlib, a C++17 compiler supporting signed 128-bit arithmetic and pdfLaTeX available, run the following from the extracted directory.

```sh
sh anc/verify.sh
sh anc/costs.sh primary
sh anc/costs.sh alternate
pdflatex -no-shell-escape moment.tex
pdflatex -no-shell-escape moment.tex
pdflatex -no-shell-escape moment.tex
```

The two cost commands are substantial. They run in separate fresh directories. In the repository, [audit/replay.sh](audit/replay.sh) also checks the earlier archive and requires byte equality for its spline proposals at this revision. The comparisons use exact arithmetic on the proposed data.
