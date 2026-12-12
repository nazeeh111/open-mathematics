# An inverse-horizon expansion and uniform comparisons for i.i.d. prophet inequalities

[Preprint](comparison.pdf) · [LaTeX](comparison.tex) · [Self-contained arXiv package](arxiv.tar.gz) · [Audit](review.md) · [Lean components](lean/) · [Status and prior work](../status.md)

At capacity $k$ and horizon $n$, $v_{k,n}$ is the infimum over known nonnegative i.i.d. laws with finite positive mean of the optimal online reward divided by the expected sum of the largest $k$ observations. The law can change with $n$.

**Theorem 1.1.** There is an absolute integer $n_0$ such that, for $1\le k\le n$, $N\ge n+2$ and $\min(n,N-k)\ge n_0$,

$$
v_{k,n}-v_{k,N} \ge \frac{\sqrt k}{25000}\left(\frac1n-\frac1N\right).
$$

In particular, only finitely many pairs $(k,n)$ can have $v_{k,n}\le\beta_k$, where $\beta_k=\lim_{N\to\infty} v_{k,N}$. Thus $\inf_{n\ge k} v_{k,n}=\beta_k$ for all sufficiently large capacities. The proof gives no numerical common threshold.

**Theorem 1.3.** For each fixed $k$, choose compact minimizers with total mean one per draw. Their prophet rewards divided by $n$ converge to a number $P_k>0$, and

$$
v_{k,n}=\beta_k+\frac{k(1-\beta_k)}{2P_k n}+o_k(1/n).
$$

The error in this expansion permits fluctuations on the scale of an adjacent difference. Theorem 1.1 uses an additional comparison of the two Bellman recursions at increments of two and three. The identity in Corollary 3.2 isolates the sign still needed for a transfer using the same compact law at the next horizon. For one choice, Section 7.1 shows that optimizing the nonnegative majorant alone cannot yield the adjacent sign from this variance estimate.

**Proposition 8.1.** At three choices and 100 draws, uniform deletion of a rejection from any optimal full-coverage flow fails to preserve its guarantee. The [exact test](deletion.py) uses all histories. The adjacent infima themselves decrease by the [three-choice theorem](../three-choice/).

## Reproduction

Run the following from this directory or from the extracted archive's `anc/` directory with Python 3.8 or later and a C++17 compiler that supports signed 128-bit integers.

```sh
sh all.sh
```

Successful exit verifies the rational constants, the joint guarantee obstruction and every capacity in the finite part of the separation estimate. The new run directory contains a table to compare with [bounds.txt](bounds.txt). Its columns are $k,T,p_0,v_0,A,c_0$ as defined in Section 6.2. [make.py](make.py) is an optional floating-point proposal routine. The [integer verifier](lag.cpp) checks the supplied [data](actions.txt) independently of how they were chosen.

The [additional checks](audit/) include a second Poisson calculation, an alternative Bellman implementation and an exhaustive deletion test. To run them from the repository use

```sh
cd audit
sh replay.sh
```

Extract [arxiv.tar.gz](arxiv.tar.gz) into an empty directory and run `pdflatex -halt-on-error -no-shell-escape comparison.tex` three times to build the paper. The bibliography is part of the source.
