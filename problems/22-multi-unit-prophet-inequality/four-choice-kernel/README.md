# Four selections at every horizon

[Preprint](four.pdf) · [LaTeX](four.tex) · [arXiv package](arxiv.tar.gz) · [Verification and contributions](review.md)

Let $v_T$ denote the infimum of the optimal online reward for four selections divided by the expected sum of the four largest observations. At each horizon one may choose any known i.i.d. nonnegative law of finite positive mean. For every $T\ge4$ the [Lean theorem](../monotonicity/lean/Prophet58/QuartComplete.lean) gives

$$
T(T-3)(v_T-v_{T+1})>\frac1{50},\qquad
v_T-\inf_{n\ge4}v_n>\frac1{150}\left(\frac1{T-3}+\frac1{T-2}+\frac1{T-1}\right).
$$

Through $T=118$ the scaled drop exceeds $1/16$. The first scaled drop lies between $0.122522765312$ and $0.122522765314$ by a separate exact envelope calculation. A credit for each remaining slot gives a single comparison for every $T\ge119$. The earlier [four-choice estimate](../four-choice/) gave a lower bound of $1/(200(T+1)^2)$ on the unscaled drop.

## Reproduction

Extract [arxiv.tar.gz](arxiv.tar.gz) into an empty directory. Use Python 3 with the standard library, pdfLaTeX and Lean 4.19.0. The pinned Mathlib project can download dependencies on first use.

~~~sh
python3 -I -B anc/check.py
python3 -I -B anc/envelope.py
python3 -I -B anc/credit.py
python3 -I -B anc/profile.py
sh anc/verify.sh
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode four.tex
done
~~~

The [application](anc/Check.lean) uses measurable decisions on prefixes of a random word and permits an independent private seed. The [verifier](anc/verify.sh) regenerates all 27 data modules before the kernel checks the arithmetic. The reductions can take considerable time. [Shared project](../monotonicity/lean/) · [Source inventory](audit/lean.sha256)

In the repository directory, use the following additional checks.

~~~sh
python3 -I -B audit/direct.py
python3 -I -B audit/endpoints.py
python3 -I -B audit/vertices.py
python3 -I -B audit/challenge.py
python3 -I -B audit/package.py rebuilt.tar.gz
cmp rebuilt.tar.gz arxiv.tar.gz
~~~

The [proposal search](audit/search.sh) supplies optional provenance for [the finite inputs](anc/inputs.txt). Only the checked integer records enter the estimates.
