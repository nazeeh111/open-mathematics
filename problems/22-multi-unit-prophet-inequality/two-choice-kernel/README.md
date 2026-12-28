# All two-choice horizons in Lean 4

> **Status for citation (2026-12-16).** For two selections in the i.i.d. prophet inequality with a known nonnegative law, the worst-case ratio of the optimal online reward to the expected sum of the two largest of n draws strictly decreases in n, by more than 1/(500n(n−1)) for every n ≥ 2. This answers the k = 2 case of the horizon-monotonicity question contributed by Will Ma, whose k = 1 case is due to Correa, Foncea, Hoeksma, Oosterwijk and Vredeveld. The framework uses the LP characterization of Jiang, Ma and Zhang. As recorded in the preprint's §1.1, Yiheng Fang proved strict separation from the limit and found the first-order correction. The full statement, including the identification of the value with the infimum over laws, is Lean-verified in Lean 4 with only the standard axioms. We have high confidence in the result. It is an unrefereed preprint.
>
> Pinned commit: [`81a59f8`](https://github.com/nazeeh111/open-mathematics/tree/81a59f8e7696eb99922a8192f31dbc5bd712c091/problems/22-multi-unit-prophet-inequality/two-choice-kernel) (branch `prophet-two-choice-pilot`, not main) · Paper: [two.pdf](https://github.com/nazeeh111/open-mathematics/blob/81a59f8e7696eb99922a8192f31dbc5bd712c091/problems/22-multi-unit-prophet-inequality/two-choice-kernel/two.pdf) (blob `82e53ce`) · [Theorem in Lean](../monotonicity/lean/Prophet58/PairComplete.lean) · [Verification record](review.md) · [How to cite](#cite)


[Preprint](two.pdf) · [LaTeX](two.tex) · [Standalone submission archive](arxiv.tar.gz) · [Theorem in Lean](../monotonicity/lean/Prophet58/PairComplete.lean) · [Verification record](review.md)

For every integer $T\ge2$,

$$
v_{2,T}-v_{2,T+1}>\frac{1}{500T(T-1)},\qquad
v_{2,T}>\beta_2+\frac{1}{500(T-1)}.
$$

Here $v_{2,T}$ is the infimum over known nonnegative i.i.d. laws of finite positive mean. The ratio compares optimal expected reward with at most two selections to the expected sum of the two largest draws. The infimum over horizons $\beta_2$ equals the limit. The result strengthens both the [earlier two-choice bound](../two-choice/transfer.pdf) and the specialization of the [all-capacity theorem](../monotonicity/monotonicity.pdf).

## Proof

* The [first three comparisons](../early-steps/) have an analytic Lean proof. Section 7 of this paper also gives a short check using the printed interval partitions.
* For $5\le T\le254$, one interval partition at each horizon from 5 to 255 bounds the reciprocal of the infimum on both sides. Downward corrections to the trial lines avoid any assumption that the optimal slopes have the proposed order.
* For $T\ge255$, a stopped exponential moment bounds the deficit below. A shifted square and two piecewise linear functions bound the cost of a deletion. All 321 rows defining the functions are checked by the kernel. One pair of functions works on the entire range.

## An additional kernel check

The [dependency replay](kernel/) checks the two-choice argument from its compiled modules. The [direct statement](kernel/PairGoal.lean) writes out the original infima and also allows different independent seed spaces at the two horizons. The [recorded run](kernel/transcript.txt) checked all 117 modules, including the application, and found only the three standard logical dependencies. [What the replay trusts](kernel/#limits)

## Standalone reproduction

Start in this directory. The archive has one LaTeX file with an inline bibliography. It contains the Lean project sources for this theorem, including its dependencies on the original product-law model, the calibrated policy and the first three comparisons. The external Lean toolchain and Mathlib packages are specified by the version files in the archive.

```sh
out=$(mktemp -d)
tar -xzf arxiv.tar.gz -C "$out"
cd "$out"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode two.tex
done
(cd anc/lean && lake exe cache get)
sh anc/verify.sh
```

The verification script runs the rational checks, generates 19 Lean files from the integer data and the two comparison functions, builds the library and checks [the application statements](anc/Check.lean). Use Python 3 and Lean 4.19.0. The Mathlib cache step can be omitted if the dependencies have already been built. A [full repository replay](../monotonicity/lean/) checks the same formal statements together with the other comparison results.

To check the numerical inequalities without Lean, run the following from the repository copy of this directory. Only the standard library is needed.

```sh
python3 -I -B anc/small.py
python3 -I -B anc/check.py
python3 -I -B anc/tail.py
python3 -I -B audit/challenge.py
python3 -I -B audit/layers.py
```

See [the first steps](verified/small.txt), [interval certificates](verified/check.txt), [long-horizon calculation](verified/tail.txt) [deliberately corrupted tests](verified/challenge.txt) and [failed layer comparison](review.md#a-separate-failed-comparison). To compare with the earlier solver and rebuild the source package, use a fresh directory.

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 ../two-choice/search.cpp -o "$out/search"
"$out/search" ../two-choice/witness.json 3 255 > "$out/legacy.txt"
python3 -I -B audit/compare.py "$out/legacy.txt"
python3 -I -B audit/package.py "$out/arxiv.tar.gz"
```

## Optional search

The [submitted data](anc/inputs.txt) suffice for the proof. To search for new witnesses, the following commands use the older search code, NumPy and SciPy. The two runs allow different orderings. If a slope order fails, the linear program tries to find heights and downward corrections for the prescribed endpoints. Floating-point proposals can differ across platforms. The exact tests determine whether any proposal works.

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 -I../two-choice audit/propose.cpp -o "$out/propose"
for n in 14 13; do
  "$out/propose" ../two-choice/witness.json "$n" > "$out/$n.txt"
done
python3 -B audit/propose.py "$out/14.txt" "$out/13.txt" > "$out/inputs.txt"
cp anc/check.py "$out/check.py"
python3 -I -B "$out/check.py"
```

## Cite

```bibtex
@misc{AbdulHadi2026ProphetTwoChoice,
  author       = {Nazeeh Abdul-Hadi},
  title        = {A formal proof of strict horizon monotonicity for two i.i.d. prophet selections},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, branch prophet-two-choice-pilot, commit 81a59f8e7696eb99922a8192f31dbc5bd712c091},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/81a59f8e7696eb99922a8192f31dbc5bd712c091/problems/22-multi-unit-prophet-inequality/two-choice-kernel}
}
```
