# Strict horizon monotonicity for the four-choice i.i.d. prophet inequality

[Preprint](four.pdf) · [LaTeX](four.tex) · [Self-contained arXiv package](arxiv.tar.gz) · [Verification](review.md) · [Lean components](lean/) · [Problem status](../status.md)

Write $r_n$ for the infimum, over known nonnegative i.i.d. laws of finite positive mean, of the optimal online four-selection reward divided by the expected sum of the largest four draws. Theorem 1.1 proves

$$
 r_{N-1}-r_N\ge \frac{1}{200N^2}\qquad (N\ge5).
$$

Consequently $r_\infty=\inf_{n\ge4} r_n=\lim_{n\to\infty} r_n\ge0.89454$ and $r_n-r_\infty\ge1/(200(n+1))$. This gives the four-choice case of both [ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) and the question on the limit in [Jiang, Ma and Zhang, §1.2](https://arxiv.org/pdf/2205.00588v5#page=6).

## How the proof reaches every horizon

For $N\ge1800$ a policy for the longer problem supplies a policy for the shorter one. The simulation follows the original decision history and tries to skip a rejection. If it reaches a boundary with a skip still due, it removes one remaining position. At the forced boundary this costs one selection. A signed variable tracks whether the skip is still needed. Its positive part gives the actual conditional probability. The [table calculation](upper.cpp) bounds both possible changes of this variable in one inequality. A [separate calculation](lower.py) uses the first-order correction to a continuous policy to get the required finite-horizon coverage bound. The argument includes steps that cross time or space knots.

For $5\le N\le1800$ the [integer verifier](proof.hpp) gives a lower bound valid for all laws and an upper bound from a bounded law with escaped mean, realized in a limit of ordinary laws. Each comparison uses a shorter lower endpoint and a longer upper endpoint. The first uses $r_4=1$. The two proofs overlap at $N=1800$.

[Proposition 7.1](odds.py) tests a different approach to the general problem. It exhibits a family closed under rescaling the odds with fixed layer means for which the restricted ratio increases from seven to eight draws at two choices. Both restricted infima are bounded. The unrestricted two-choice infima decrease by the [two-choice theorem](../two-choice/).

## Reproduction

Use Python 3.8 or later with assertions enabled and a C++17 compiler supporting 128-bit integers. Run in this directory or in the archive's `anc/` directory.

```sh
sh all.sh
```

This writes into a new `run.*` directory. Successful exit checks the full table, the coverage and odds calculations, every finite witness and every gap. See [bounds.txt](bounds.txt) for one run, in columns $n,2^{61}l_n,2^{61}u_n$. Floating point is used to find finite witnesses. Integer checking determines acceptance. The saved endpoints alone do not establish the bounds.

For additional tests with independent implementations, run the following from this directory.

```sh
cd audit
sh replay.sh
```

The audit includes six ordinary finite-law replacements of the escaped mean and independent interval checks on the full policy mesh. For the optional ordinary-law test at all 1,796 horizons, compile `../search.cpp` from `audit/` as `search` and run `python3 -I -B ordinary.py ./search --all` there.

For the paper, extract [arxiv.tar.gz](arxiv.tar.gz) into an empty directory and run `pdflatex -halt-on-error -no-shell-escape four.tex` three times there. The bibliography is included in the main file. The ancillary programs can be run separately.

The scope is four choices. The unrestricted conjecture and its full formalization remain open in this work.
