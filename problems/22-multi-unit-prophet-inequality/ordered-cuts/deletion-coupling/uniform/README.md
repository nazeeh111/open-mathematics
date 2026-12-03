# Uniform rejection deletion fails at every optimum in four games

With two selections and $N=8,9,10,11$ draws, let $D$ delete one uniformly chosen rejection from each decision word. For a distribution $\pi$ on long words, write $R_N(\pi)$ for its normalized [ordered-cut guarantee](../../README.md), with $R_{N-1}(D\pi)$ the corresponding short guarantee. The certificates give
$$
\max_\pi\min\{R_N(\pi),R_{N-1}(D\pi)\}<\operatorname{val}(2,N).
$$

| Long horizon $N$ | Joint upper bound | Long value lower bound | Certified separation |
| --- | ---: | ---: | ---: |
| 8 | 0.8710751055 | 0.8710934381 | 0.0000183326 |
| 9 | 0.8673412176 | 0.8673610248 | 0.0000198072 |
| 10 | 0.8642416558 | 0.8642560502 | 0.0000143945 |
| 11 | 0.8617588459 | 0.8617637775 | 0.0000049317 |

The separation column rounds the difference of the underlying exact fractions downward. For every long optimizer, the uniform projection therefore gives an ordered-cut guarantee strictly smaller than its original long guarantee.

The full threshold guarantee of a fixed feasible flow is the infimum of its normalized sum of statewise minima. Replacing those minima by the corresponding terms of one ordered cut only raises the sum, so the full guarantee is at most the ordered-cut guarantee of the same flow. The optimal values of the two games agree by the ordered-cut theorem. A full optimizer is therefore also an ordered-cut optimizer, and its projection loses the original guarantee even when measured by the full threshold score. The conclusion concerns uniform deletion. The adjacent-horizon conjecture compares the maxima over all short and long flows.

## Exact replay

For each game the data contain a probability mixture of normalized long cuts and normalized short cuts evaluated on $D\pi$. Every cut in the mixture is at least the smaller of the two guarantees. The mixture is linear in $\pi$, so its largest value is attained on a single long word. The verifier enumerates the $\binom N2$ words and deletes each possible rejection directly to evaluate the projected short cuts. This gives the joint upper bound.

Independently, the verifier checks the stored feasible beta potential and [evaluates its beta objective](../../../extremal/beta-potentials/README.md) using exact rational arithmetic. Reciprocating a certified upper bound on the maximum beta objective gives the long value lower bound. Strict separation proves the claim.

From this directory run:

~~~sh
python3 verify.py
~~~

Discovery used the comparison rectangle for the long words. If $m=N-2$ and $x_{a,b}$ is the probability that selection $a$ precedes rejection $b$, the projected entry is $(1-b/m)x_{a,b}+(b/m)x_{a,b+1}$ with $b$ indexed from one. A grid linear program arose by taking shortest comparator paths on both rectangles. Its dual multipliers supplied the stored mixture, rounded to rational masses of total one. A damped Newton solve of the beta potential supplied the long witness. Neither the grid coverage nor the numerical solver is used by the exact replay.

## Deletion rules close to uniform

Let a deletion rule choose the rejection rank from a probability vector $K_w$ conditional on each long word $w$. Write $U$ for the uniform rank distribution and use $\operatorname{TV}(K_w,U)=\frac12\sum_d|K_w(d)-U(d)|$. For each word and rank $d$, let $g(w,d)$ be the weighted sum of the short normalized cuts in the same dual mixture after deleting rank $d$. The change in the conditional average of $g$ is at most
$$
\operatorname{TV}(K_w,U)\bigl[\max_d g(w,d)-\min_d g(w,d)\bigr],
$$
since the mass transferred between ranks is their total variation distance. Let $M$ be the maximum oscillation in brackets over all words. When averaged over $\pi$, the joint upper bound can therefore increase by at most $M\mathbb E_\pi\operatorname{TV}(K_W,U)$.

The verifier computes $M$ exactly by enumeration and divides the certified separation by $M$. The same strict obstruction holds whenever the average total variation is strictly less than the following downward-rounded radii.

| Long horizon $N$ | Average-TV radius |
| --- | ---: |
| 8 | 0.0001768309 |
| 9 | 0.0002089284 |
| 10 | 0.0001650602 |
| 11 | 0.0000615015 |
