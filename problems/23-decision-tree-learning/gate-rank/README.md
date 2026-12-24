# Learning monotone decision trees

**Constructive partial results for [Blanc, Lange, Qiao and Tan, §4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4).** The [learner](code/adaptive.py) takes the dimension, a leaf bound, an error tolerance and a membership oracle. It returns an explicit ordinary tree. The size and uniform error bounds hold on every promised input. **Polynomial total time is proved in several regimes. The general time bound here is quasipolynomial.**

For an increasing Boolean function let $L$ be its minimum number of leaves and let $H$ count its minimal ones and maximal zeros together. A leaf can contain at most one of these points. The [first paper](profiles.pdf) measures how many leaves an optimal tree uses beyond this lower bound. If $L=H$, a short certificate at an actual node identifies every favorable test on a particular path through that node. When equality fails, a rank search handles the exceptional leaves without being told their positions. The learner does not need $L$ or $H$.

| Manuscript | Main claims | Files |
| --- | --- | --- |
| [Learning monotone decision trees near the extremal-point bound](profiles.pdf) | Time $2^{O(\log^2(2+L-H))}\operatorname{poly}(n,s,1/\epsilon)$. An exact algorithm uses disjoint obstructions on at most four free variables. | [LaTeX](profiles.tex) · [Source bundle](profiles.tar.gz) · [Algorithms](code/rank_lifts.py) |
| [Proper learning of monotone decision trees via read-once formulas](monotone.pdf) | Hidden gates with at most $c$ classes of interchangeable inputs each give $2^{O(c)}\operatorname{poly}(n,s,1/\epsilon)$ time. The rank bound is independent of formula depth. Other results cover conflicting pairs, learning from examples and approximate swaps. | [LaTeX](monotone.tex) · [Source bundle](monotone.tar.gz) · [Algorithms](code/learner.py) |
| [Influences and short certificates in monotone decision tree learning](greedy.pdf) | Mixing two broad split rules can force superpolynomially many leaves at any fixed error below $1/2$. The learner may use arbitrary training and a sublinear per-path budget of exceptions. | [LaTeX](greedy.tex) · [Source bundle](greedy.tar.gz) · [Finite tests](code/verify_greedy.py) |

## Run the learner

Use Python 3.10 or later from [code](code/). Inputs are integers in $[0,2^n)$. Bit $i$ has mask $2^i$. A leaf is a bit. An internal node stores a single mask and its two children. The oracle below uses five unknown minterms on six bits.

```python
from fractions import Fraction
from adaptive import learn
from trees import predict, summary

def ask(x):
    return int(any(x & p == p for p in (28, 42, 50, 52, 57)))

report = {}
tree = learn(6, 12, Fraction(1, 8), ask, stats=report)
print(summary(tree), report)
print(sum(predict(tree, x) != ask(x) for x in range(64)))
```

The comparison tree and all structural parameters are hidden. The size bound $s\ge1$ is a promise, and $0<\epsilon<1$. The oracle must answer consistently and coordinatewise monotonically. The algorithm is deterministic, so the probability requirement holds with certainty in this model. Its output need not be increasing. Large polynomial factors, especially the small-bias sets and the fully expanded cutoffs, can make direct runs expensive.

## Why the combined entry point works

The three individual algorithms have sound trials. Their sufficient parameters control when a trial must succeed. A success on an earlier trial still meets the requested accuracy. At integer cost $t$, [adaptive.py](code/adaptive.py) tries the following.

* For class limit $\ell$ and restart budget $j$ with $\ell-1+j=t$, it uses the [pair](code/combined.py) and [four-bit](code/separated.py) trials. With $j=0$ the second includes the ordinary gate learner. To bound the output size in every case this entry point limits $j$ to $b=\lceil\log_2 s\rceil$.
* At square costs $t=k^2$ it tries the [certificate learner](code/rank_lifts.py) with exception budget $\min(s,2^k-1)$.

Let $\mu_\ell$ and $\nu_\ell$ denote the two packing numbers after excluding pairs in a common admissible module, as in Theorem 5.6 of the gate paper and the substitution theorem of the extremal-point paper. Put $p_\ell=\min(\mu_\ell,\nu_\ell)$. For $n\ge1$ a successful trial occurs by

$$
T=\min\left(\lceil\log_2(1+L-H)\rceil^2,
 \min_{\ell\ge1,\ p_\ell\le b}(\ell-1+p_\ell)\right).
$$

Indeed $p_\ell=0$ once the entire function admits that class limit, certainly at $\ell=n$. A packing budget $j$ suffices whenever it covers the corresponding packing number. The exception trial suffices at $a\ge L-H$. The end of the loop is therefore safe. Summing the trials gives $2^{O(1+T)}\operatorname{poly}(n,s,1/\epsilon)$ total time. This is polynomial for $T=O(\log(2+ns/\epsilon))$. For the pair and four-bit trials the depth is at most $4b+3(17b+\lceil\log_2(1/\epsilon)\rceil)$. For a certificate trial with $r\le1+b$ there are at most $s\,2^{3(r+\lceil\log_2(8/\epsilon)\rceil)}$ leaves. These bounds count every occurrence. For the strongest individual guarantees, including at most $s$ leaves when $L=H$, use the [specific entry points](code/README.md).

## Evidence and limitations

* The [statement and reduction audit](literature.md) explains why the prior conditional obstruction for general targets does not settle this milestone. The [previous project](../README.md) and the papers retain the original credits.
* [Verification and contributions](verification.md) distinguish mathematical proofs, computational evidence, AI review and the [Lean 4 coverage](lean/README.md). The manuscripts are unrefereed. No arXiv submission is claimed.
* The [executable checks](code/README.md) cover every increasing truth table through five variables, a separate six-bit census, greedy counterexamples and very small-probability branches.
* The [remaining problem](research.md) identifies the unproved step, a testable direction and its failure cases.
