# Learning decision trees from hidden read-once formulas

[Paper](threshold.pdf) · [LaTeX](threshold.tex) · [arXiv source bundle](threshold.tar.gz) · [Verification and contributions](verification.md) · [Problem record](../README.md)

**Constructive partial result.** Let an increasing function have a tree of at most $s$ leaves. Assume it also has a formula in which each input occurs at most once. Its gates can be any increasing truth tables on at most $d$ inputs together with thresholds that count successes on arbitrarily many inputs. Fix $d\ge3$. Neither representation is supplied.

A deterministic learner uses membership queries to identify the hidden formula, then returns an explicit tree of uniform error at most $\epsilon$. Its running time is polynomial in $n,s,1/\epsilon$ for fixed $d$. The output can be larger than $s$. For unknown input signs, pivotal tests and independent pinning give success probability at least $2/3$.

This addresses a subclass of the [monotone milestone in BLQT, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). Allowing $d$ to grow with $n$ can make the search and output bounds superpolynomial. The general monotone question remains open in this investigation.

## The two algorithms

1. **Identification.** Theorem 2.3 checks a proposed formula by selecting a face for each attainable essential table on at most $d$ coordinates. To add an input, Theorem 3.1 recovers its parent gate, including groups hidden when a threshold became an AND or OR. The [syntax](code/syntax.py), [face selection](code/checking.py) and [insertion](code/insertion.py) routines implement the proof.
2. **Evaluation.** Theorem 5.1 plans an exact strategy using at most $8(d+1)$ times the minimum tree rank in prediction mistakes. A prediction is a guess of a raw input bit before it is queried. Lemma 4.3 bounds what happens when a child has the same rank as its parent. [The evaluator](code/oriented.py) expands only to the depth justified by Lemma 7.1. It stores no oracle in the output.

For formulas using only gates that count successes, Proposition 6.3 offers a different route. The [threshold learner](code/learner.py) uses the earlier recovery method of [Bshouty, Hancock, Hellerstein and Karpinski](https://doi.org/10.1007/BF01205054), followed by the fixed evaluation order. A finite difference argument at sixth roots of unity bounds the cost of that order by $1+10\lceil\log_2 s\rceil$. The [Lean proof](../barrier/lean/Direct/FanOutput.lean) covers this conversion for normalized formulas. The [signed implementation](code/signed.py) treats the threshold basis. The corollary in the paper also applies to the mixed basis.

## Run an example

Use Python 3.10 or later from this directory. Assignments are integer masks with coordinate $i$ in bit $i$. A returned tree is a Boolean or a triple of a zero-based bit index, its zero child and its one child. The four-input gate below has three minimal positive pairs. Its two selector bits determine whether either data bit matters.

~~~sh
cd code
python3 -B - <<'PY'
from fractions import Fraction
from oriented import learn
from learner import predict

def oracle(x):
    return any(x & pair == pair for pair in (3, 5, 10))

tree, stats = learn(4, 16, Fraction(1, 8), oracle, d=4)
wrong = sum(predict(tree, x) != oracle(x) for x in range(16))
print(stats, "wrong labels", wrong)
if wrong:
    raise RuntimeError("truth table mismatch")
PY
~~~

The final loop has access to the oracle for evaluation only. The learned tree needs no further queries.

## Reproduction

From the directory containing this file, rebuild both copies of the paper from the one-file bundle and replay the finite checks. The build requires pdfLaTeX, amsart, amssymb, hyperref and microtype.

~~~sh
set -eu
python3 -B package_preprint.py
for check in gates queries deep pivotal mixed
do
  python3 -BO "code/$check.py" | cmp - "code/$check.json"
done
~~~

The [verification record](verification.md) identifies the scope of each check and the pinned replay.
