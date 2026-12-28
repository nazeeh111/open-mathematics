# Finite support and uniform lists in i.i.d. prophet inequalities

[Preprint](list.pdf) · [LaTeX](list.tex) · [arXiv source package](arxiv.tar.gz) · [Verification and contributions](review.md)

For a known nonnegative law of finite positive mean, the decision maker selects at most $k$ of $n$ independent draws and the prophet takes the best $k$. Write $v_{k,n}$ for the infimum of the ratio of their expected rewards over such laws. A witness at $n>k$ is a law whose ratio is strictly below $v_{k,n-1}$. The law at the shorter horizon is unrestricted.

## How many rewards are needed?

For every fixed $k$, the least support size of a witness is of order $n$. For a uniform list the draws sample indices independently with replacement. Entries may repeat and may be arbitrary nonnegative real numbers. If $L_{k,n}$ is the least sufficient list length, then

$$
L_{1,n}\sim \beta_1 n^3,\qquad L_{k,n}=\Theta_k(n^2)\quad(k\ge2),
$$

where $\beta_1$ is the limiting one-choice ratio. One can meet the two size orders simultaneously. Theorem 1.3 also gives leading constants for the approximation error with $s$ distinct values when $1\ll s\ll n$, and for equally likely entries when $n\ll L\ll n^2$. Here both inequalities between scales mean that the smaller scale divided by the larger tends to zero.

These comparisons use the earlier [adjacent estimates](../uniform-lower-bound/) and [upper bound](../uniform-differences/). The finite error estimates in Theorem 1.1 are independent of the adjacent gap. The [previous integer construction](../bounded-witnesses/) gives a finite witness and a shorter-horizon policy.

## Holding the horizon fixed

Let $v_{k,n}(\infty,L)$ restrict the law to a uniform list of length $L$. For every $n\ge2$ and one choice, the ratio is one at lengths one and two and strictly decreases thereafter. For every fixed $2\le k<n$, it has strict local minima at arbitrarily large lengths. With two slots in three draws,

$$
v_{2,3}(\infty,9)=\frac{1809}{1934}
<\frac{1700}{1817}=v_{2,3}(\infty,10).
$$

The [exact example](anc/example.py) checks each lower bound over the entire list class and each upper bound on an explicit list. The [Lean application](anc/Check.lean) verifies the increase $847/3514078$. The [proof of the two exact infima](anc/Ticket/Exact.lean) supplies the individual values. Both experiments have the same number of draws. This increase is consistent with the [strict decrease in the unrestricted horizon problem](../monotonicity/).

## Reproduction

Extract the submission package into an empty directory. It includes the typesetting source, the complete local Lean sources for the application and the primary exact programs. With pdfLaTeX and Python 3, run the following from that directory.

```sh
for pass in 1 2 3
do
    pdflatex -halt-on-error -no-shell-escape list.tex
done
python3 -I -B anc/example.py
python3 -I -B anc/small.py
python3 -I -B anc/range.py
```

With Lean 4.19.0, Lake and the pinned Mathlib dependencies, run `sh anc/verify.sh` from the same directory. This checks the sources and repeats the arithmetic before building the local library and the twelve modules. The [report](verified/lean.txt) lists the dependencies of the application and the results it uses. Section 10 details the formal scope. In particular, the length $12n^2$ suffices at two choices for every $n>2$ by a formal proof. The one-choice comparison as $L$ varies uses the exact computations in Section 6 outside Lean.

For the separate calculations and source checks run these commands from this repository directory with Node.js 22 or newer and Python 3.

```sh
node audit/backwards.mjs
node audit/series.mjs
node audit/compare.mjs
python3 -I -B audit/nearby.py
python3 -I -B audit/controls.py
python3 -I -B audit/package.py /tmp/prophet-lists.tar.gz
```

The [verification record](review.md) explains which inputs can be checked independently and which earlier theorems each conclusion uses.
