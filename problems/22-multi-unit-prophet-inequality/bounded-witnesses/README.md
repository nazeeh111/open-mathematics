# Finite reward laws for adjacent i.i.d. prophet inequalities

[Preprint](height.pdf) · [LaTeX](height.tex) · [Self-contained source archive](arxiv.tar.gz) · [Lean application](anc/Check.lean) · [Verification and contributions](review.md)

How large must the rewards be to beat the optimal worst-case guarantee for one fewer observation? Normalize the known, nonnegative i.i.d. input to mean one. Write $v_{k,n}(B)$ for the infimum of the ratio of optimal online reward to the expected top-$k$ sum under an upper endpoint $B$, and $v_{k,n}$ for the unrestricted infimum.

For $n>k\ge1$ and $B\ge1$,

$$
0<v_{k,n}(B)-v_{k,n}\le 1-\frac{B}{n}\mathbb E\min(k,\mathrm{Bin}(n,1/B))
\le\frac{\binom n{k+1}}{n B^k}.
$$

The minimizing law under the cap is unique and uses at most $k(n-k)+2$ distinct rewards. By the [adjacent comparison](../uniform-lower-bound/), an ordinary finite law has ratio strictly below **every** shorter-horizon law's ratio whenever $\sqrt{k}(k+1)!\, B^k\ge 400n^{k+2}$. In particular $B=7n^2$ suffices for two selections at every horizon.

For fixed $k$, the infimum $b_{k,n}$ of the caps permitting such a witness has order $n^{1+2/k}$. Theorem 1.3 gives its leading term in terms of the actual adjacent difference. For two selections it gives

$$
\lim_{n\to\infty}\frac{b_{2,n}}{n^2}=
\sqrt{\frac{\beta_2 c_2^3}{6(1-\beta_2)}} ,
$$

with the limiting ratio $\beta_2$ and the limiting escaped mean $c_2$ of the unrestricted compact optimizers. For fixed budgets Theorem 4.2 also gives a positive gain of order $B^{-2k}$ in reciprocal ratio from reoptimizing after clipping.

## How large must the largest reward be?

The two-choice critical caps increase strictly from 3 through 42 draws. Two integer programs [enclose 41 critical caps](verified/witness.txt) in intervals of width $10^{-20}$. Three examples illustrate how to read the results.

| Selections | Draws | Strict bounds on $b_{k,n}$ | Least sufficient integer cap |
| ---: | ---: | --- | ---: |
| 2 | 42 | $177.20721503<b_{2,42}<177.20721504$ | 178 |
| 5 | 29 | $7.94868810<b_{5,29}<7.94868811$ | 8 |
| 7 | 21 | $3.33418241<b_{7,21}<3.33418242$ | 4 |

At 42 draws, a two-choice trial under cap 179 has ratio below $0.843758682$, and $v_{2,41}>0.843760075$. Applying the same recipe at cap 178 fails. A [different law](anc/caps.txt) succeeds below 178, and the lower certificate excludes **every** law under cap 177. This is the first pair where [exact deletion between optimal flows](../adjacent-optimizers/) fails. The strict comparison between the two infima holds.

## How many equally likely outcomes suffice?

Section 8 gives a list of $L$ nonnegative integers, with repetitions allowed, and a shorter policy on the same quantile grid. One may take $L=512n^3$ for one choice and $L=\lceil32n^2/k\rceil$ for $k\ge2$. The integers are at most $4096n^2L$. The order of the length is sharp at one and two choices. Two rational linear programs find the certificates in time polynomial in $n$. The shorter bound includes a correction for the gaps between grid points. At one choice and three draws the [exact test](audit/lists.py) shows how omitting that correction can overstate the shorter infimum.

## Generating a certificate from the two budgets

For two selections and six draws, run

~~~sh
node audit/find.mjs 2 6 | python3 -I -B audit/check_list.py 2 6
~~~

The [search](audit/find.mjs) starts from just $k$ and the longer horizon $n$. The [independent checker](audit/check_list.py) accepts one JSON object on standard input. It prints inequalities for the two separate infima. The output for this example is

$$
v_{2,6}\le \frac{284405707943998258176}{320460319980292833889}
<\frac{221873}{250000}\le v_{2,5}.
$$

The arguments of the checker specify the claimed pair. They must match the integer fields `k` and `n`. Other integers are unsigned decimal strings. The array `atoms` contains pairs of reward and multiplicity in strictly decreasing reward order. Their total multiplicity is $L$ of (8.1). The array `rates` gives the shorter policy numerators with denominator $R$ in row order $(j-1)(n-1-k)+b-1$ for $j$ remaining selections and $b$ remaining rejections. The two entries of `bound` encode a rational separator as numerator and positive denominator.

The checker calculates the optimal reward by maximization after each observation. It computes the prophet reward from the full binomial sum. Each affine piece of the shorter coverage must dominate a tangent of the target on $[0,1]$, as in (6.2). Thus the verification uses the original infima and needs neither the general horizon theorem nor the interpolation estimate. Run `python3 -I -B audit/test_lists.py` for a [reproduction with adverse tests](verified/search.txt). The solver is designed for small horizons. It uses exact simplex pivots and can be slow as the rectangle grows. The polynomial bit complexity in Proposition 8.4 uses a polynomial-time rational linear programming algorithm.

## Reproduction

With Node.js 18 or newer and Python 3.10 or newer, run these commands here or in the extracted archive. Both programs use only standard libraries.

~~~sh
node anc/ordinary.mjs
python3 -I -B anc/witness.py
~~~

For the additional [cap checks](verified/nearby.txt), run `python3 -I -B audit/nearby.py` in the repository using the published transcripts from both articles.

For the [42 uniform lists and shorter policies](verified/lists.txt), run `python3 -I -B audit/lists.py` here. This uses the explicit example from Remark 8.5 and the original records of the preceding article. It requires no optimization software.

The [supplementary application](audit/Original.lean) compares one two-choice sample against all shorter laws and gives an equivalent finite set of witness questions for strict decrease. To reproduce the [three reports](verified/original.txt) from the repository after building the common Lean project, run

~~~sh
(cd ../monotonicity/lean && lake env lean -j1 ../../bounded-witnesses/audit/Original.lean)
~~~

A [second supplement](audit/Coverage.lean) proves sufficiency of the coverage test in Proposition 7.1 and the exact formula for one selection from two draws under any cap greater than one. To reproduce the [dependency reports](verified/coverage.txt), run

~~~sh
(cd ../monotonicity/lean && lake env lean -j1 ../../bounded-witnesses/audit/Coverage.lean)
~~~

The [first set of trials](../adjacent-optimizers/anc/input.txt) is shared with the preceding article. The [second set](anc/caps.txt) is specific to this paper. The archive includes both in its own `anc` directory along with the Lean sources. To compile the article and run the formal checks from the extracted archive, use

~~~sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape height.tex || exit 1
done
sh anc/verify.sh
~~~

The project uses Lean 4.19.0 and a pinned Mathlib revision. The [scope](review.md) separates the inequalities checked by Lean, the proofs using real analysis and the exact finite computations.
