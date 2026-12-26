# Stability and deletion of optimal flows in i.i.d. prophet inequalities

[Preprint](turn.pdf) · [LaTeX](turn.tex) · [Complete source archive](arxiv.tar.gz) · [Verification](review.md) · [Formal application](anc/Check.lean)

The optimal two-choice edge flow is unique at every horizon. Its distance to a competing flow is bounded by a constant times the square root of the lost guarantee. In any capacity the corresponding linear bound holds exactly when the prices of a compact minimizing pair are distinct.

With two selections, a coupling by deleting one rejection can realize the optimal edge flows at both horizons through 41 draws. The first failure is at 42. With both path decompositions free, the least possible maximum loss from the two separate optima is strictly between $J/10^{30}$ and $(J+1)/10^{30}$ for $J=4385535361009756167496$.

This is an obstruction to reaching the shorter optimum by deletion. The [strict decrease](../two-choice-kernel/) of the original infima holds at this pair. The [general deletion rule](../rejection-rank/) retains a strict improvement over the longer guarantee.

The [backward](verified/proof.txt) and [forward](verified/forward.txt) calculations enclose each infimum separately in an interval of width $10^{-40}$. Subtracting the upper endpoint at 42 from the lower one at 41, and conversely for the upper bound, gives

$$
0.00015833466853327752 < v_{2,41}-v_{2,42} < 0.00015833466853327753 .
$$

The event that obstructs deletion is saving both selections until the last two draws. Its probability increases from below $0.040313$ to above $0.040349$. Deleting any rejection from a word ending in two selections preserves that ending, which would force the opposite weak inequality.

## Reproduction

From the extracted archive run

~~~sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape turn.tex || exit 1
done
sh anc/verify.sh
~~~

The standalone project uses Lean 4.19.0 and a pinned Mathlib revision. To replay the arithmetic only, use Python 3.10 or later from this directory or the extracted archive. No third-party Python packages are required.

~~~sh
for name in proof forward controls; do
  python3 -I -B "anc/$name.py" || exit 1
done
~~~

[Recorded outputs](verified/) · [Trial flows and prices](anc/input.txt) · [Simultaneous loss inputs](anc/joint.txt) · [Lean inventory](audit/lean.sha256)
