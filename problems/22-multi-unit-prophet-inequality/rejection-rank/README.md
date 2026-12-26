# Deleting a rejection in the multi-unit i.i.d. prophet inequality

[Preprint](rank.pdf) · [LaTeX](rank.tex) · [Self-contained source package](arxiv.tar.gz) · [Lean application](anc/Check.lean) · [Verification and contributions](review.md)

Start with an optimal longer flow at $N=k+M$. Sample its Markov decision word, mark one of its $M$ rejections and delete it. The new word has all $k$ selections. Its edge masses give an online policy that beats the longer infimum simultaneously at every reward level of positive tail probability. This uses the [earlier cost estimates](../monotonicity/) for the numerical gain.

The conditional rank law has mean total variation at most $2\sqrt{\min(k,M)}/M$ from uniform. For $D=\sqrt{kM/N}$, the mean variation is asymptotic to $cD/M$ when both budgets grow, with $0.29708732<c<0.29708733$. This constant describes the constructed kernel.

## Five of twenty-nine

Fix any optimal flow at five selections in twenty-nine draws. The table bounds the least mean total variation from a uniform rejection needed to preserve its guarantee at twenty-eight draws. All bounds are strict.

| Restriction | Lower bound | Upper bound |
| --- | ---: | ---: |
| Choose the realization of the fixed flow | 0.000041749 | 0.000041751 |
| Use the Markov realization | 0.000056148 | 0.000056153 |
| Choose the rank independently of the word | 0.00122339 | 0.00122340 |

A realization is a distribution on decision words with the specified edge masses. For an independent rank the projection only sees those masses. A word-dependent rank can exploit differences between realizations. These are distances for constrained ways of transferring a policy. They are separate from the two infima in [ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html).

## Reproduction

From an empty directory containing the extracted source archive, run

~~~sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape rank.tex || exit 1
done
sh anc/verify.sh
~~~

The archive includes the Lean sources and dependency pins. The build uses Lean 4.19.0 with Mathlib. To replay only the arithmetic, run the following from this directory or the extracted archive with Python 3.10 or later. No third-party Python libraries are needed.

~~~sh
for name in flow repair moves integral replay words series controls; do
  python3 -I -B "anc/$name.py" || exit 1
done
~~~

[Recorded outputs](verified/) · [Trial flow and dual prices](anc/flow.txt) · [Lean inventory](audit/lean.sha256)
