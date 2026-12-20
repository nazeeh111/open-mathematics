# Approximate Dirichlet inversion and distances in Latin squares

[Paper](rational.pdf) · [LaTeX](rational.tex) · [arXiv source bundle](rational-arxiv.zip) · [Finite checks](checks/) · [Lean 4](lean/) · [Attainment question](../)

**Partial result.** Let $n=p-1$ for a sufficiently large prime $p$. One Latin square satisfies both

$$
\max_{i\ne j}|D(i,j)-n(n+1)/3|\le
n\exp\left(-\frac{\log n}{(\log\log n)^C}\right),
\qquad I(L)\le n^{2+o(1)}
$$

for an absolute constant $C$. The maximum error is $o(n/(\log n)^a)$ for every fixed $a$. The construction applies to infinitely many eligible orders by taking primes $p\equiv2\bmod3$. The shifts are cyclic in the **position table**. All distances between columns use the line.

Theorem 1.2 also allows independent changes on a sparse set of inverse pairs. In the parameter range of that theorem, at most $p/N$ inverse pairs are excluded from selection. Any list of up to $\exp(T)$ allowed pairs can be given targets in $[-1,1]$ for the signed error divided by $p$. All pairs, including the ones excluded from selection, have normalized error within $\exp(-T)$ of the target function extended by zero.

## Why this leaves a gap

At $n\equiv1\bmod3$, equality in the imbalance bound requires every distance error to be exactly $-2/3$ or $4/3$. Theorem 7.1 gives a lower bound when the signed mean rank change from the shifted Williams design has an expansion on arithmetic progressions with $W^7\le c_0 p$. In (7.1), $W$ combines the mean squared maximum displacement with the absolute coefficients weighted by the $3/2$ powers of the progression moduli. The maximum error is at least $c_1 p/W^4$. It permits independent column reversals, multipliers and inversions. For the specific construction proving Theorem 1.1, Corollary 7.4 forces maximum error at least $p^{1-o(1)}$ and total imbalance at least a constant times $p^2\log^2 p$. Thus this construction misses equality for sufficiently large eligible orders. The unrestricted question and order 88 remain open.

The [previous construction](../smoothing/) used integer Fourier frequencies and obtained a sublinear maximum error. With bounded columnwise maximum movements and $o(p)$ total variation of the mean movement in residue order, its lower bound forces a maximum error of at least a positive constant times $p$. The new construction uses rational frequencies modulo $p$ and permits large variation in residue order. The progression hypothesis gives a way to analyze these changes. An exact construction must escape the relevant size bounds. No obstruction to unrestricted attainment follows.

The [one-deletion theorem](../deletions/) addresses a separate approach. After deleting a row and a symbol from a perfectly balanced table, any Latin repair with root mean square rank movement $o(\sqrt n)$ has $I(L)\ge(\pi/36-o(1))n^3$.

## Tools used in the proof

* [Section 2](powers.tex) bounds the sum of absolute values of a Dirichlet convolution power of a truncated sine sequence. The geometric factor has the correct order, as seen by testing against a completely multiplicative function.
* [Section 3](inverse.tex) builds an approximate inverse on the positive rationals. The unknowns are indexed by numerators and by the number of prime factors of the denominator with multiplicity.
* [Sections 4](williams.tex) and [5](paths.tex) express the first variation of the distance as a sum at two neighboring vertices of a path. An inverse can be chosen for each point mass so that the additive frequencies remain far from zero.
* [Section 6](rounding.tex) implements the changes by disjoint exchanges and controls the total error by Fourier estimates.
* [Section 7](progressions.tex) tests the changes against boxes of rational ratios and bounds the terms from arithmetic progressions.

## Reproduction

From this directory, run the following commands with Python 3.10 or later and Lean 4.19.0. The [extracted archive instructions](ancillary.txt) give the equivalent paths after unzipping. The bundle contains the needed earlier Lean modules as well as the manuscript.

```sh
python3 -B checks/products.py
python3 -B checks/quotients.py
python3 -B checks/paths.py
python3 -B checks/exchanges.py
python3 -B checks/response.py
python3 -B checks/progressions.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true RationalCheck.lean
```

The finite programs compare ordered factor groupings with direct convolution, solve small systems and check them against direct rational sums, verify the path recursions, exercise exchanges on Latin squares, compare discrete signed changes with their Fourier terms, and test progression phases and box averages. They use small parameters and do not estimate where the asymptotic theorem first applies.

The [Lean audit](lean/RationalCheck.lean) includes the equality criterion, product tables, initial distances and crossing bounds from the earlier development. New modules cover [reduced indices](lean/QuotientIndex.lean), [finite inversion given power and error bounds](lean/FiniteSystem.lean), [path identities](lean/RatioPath.lean), [branch exchanges](lean/BranchSwap.lean), [the common term from the second moment](lean/Conserve.lean) and [progression arithmetic](lean/Progression.lean). The prime sum, power and norm estimates, full path lifting, Fourier and concentration arguments and resulting existence theorems remain proofs in the manuscript. The dependencies are pinned in [the manifest](lean/lake-manifest.json).

## Credits

Nazeeh Abdul-Hadi. The question is due to Xia, Gomes, Selman and Szeider. The manuscript credits the earlier public certificates and uses the Williams design studied by Wang, Xiao and Xu and the shifted permutation of [Latin squares of small imbalance](../imbalance.pdf). OpenAI Codex assisted with proof development, writing, code, formalization and checks. Six fresh-context automated readers reviewed the construction and converse in separate parts. This is an unrefereed manuscript.
