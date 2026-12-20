# Row distances in Latin squares after deleting rows and symbols

[Paper](deletions.pdf) · [LaTeX](deletions.tex) · [arXiv source bundle](deletions-arxiv.zip) · [Tests](checks/) · [Lean 4](lean/) · [Attainment problem](../)

**Partial result.** Every order $n\ge2$ admits one Latin square in which every row pair satisfies

$$
\left|D(i,j)-\frac{n(n+1)}3\right|\ll n^{101/80}\sqrt{\log n}.
$$

Here $D$ sums ordinary absolute differences of positions over the symbols. This estimate uses the published prime interval theorem of [Baker, Harman and Pintz](https://doi.org/10.1112/plms/83.3.532). On a set of orders of natural density one, [Jia's theorem](https://doi.org/10.4064/aa-76-1-21-84) gives $O_\varepsilon(n^{41/40+\varepsilon})$ for every fixed $\varepsilon>0$. The minimum sum of errors remains open at orders congruent to one modulo three.

## One deletion

Delete one row and one symbol from a Latin position table $Q$ of order $N=n+1$, then restore both permutation conditions to obtain $P$ of order $n$. To compare ranks use midpoint coordinates $q=(Q-1/2)/N$ and $z=(P-1/2)/n$. The root mean square movement in ranks is $(\sum_{i,x}(z_{ix}-q_{ix})^2)^{1/2}$ on the matched cells.

If $Q$ is perfectly balanced and the root mean square movement is $o(\sqrt n)$, the following are asymptotic lower bounds. Each coefficient allows a subtracted $o(1)$.

| Error measured on $P$ | Sharp leading term |
| --- | --- |
| Total absolute error $I(P)$ | $\pi n^3/36$ |
| Root mean square over distinct pairs | $\sqrt{2/45}\,n$ |
| Largest absolute error | $2n/3$ |

One repair attains all three asymptotics and every fixed intermediate moment for **any one deletion** from the folded multiplication table with $2N+1$ prime. At eligible orders this gives a concrete obstruction to using small changes to reach the quadratic target for $I(P)$. The lower bounds cover arbitrary perfectly balanced starting squares. The proof also compares the sum of normalized error norms when both tables have nonzero errors.

## Several deletions

Let $N=n+r$ with $2N+1$ prime. Start with the folded multiplication construction of [Le Bras, Perrault and Gomes](https://hdl.handle.net/1813/28697). Delete $r$ rows and $r$ symbols.

- For $1\le r\le n^\alpha$ with fixed $\alpha<1/3$, every choice of deletions has a repair with maximum distance error at most $(2/3+o(1))nr$ and maximum movement at most $n^{1/3}$ ranks, for sufficiently large $n$. The leading constant is sharp for $r=o(\log n)$ under the displacement bound of Theorem 1.4.
- For $1\le r\le n^{13/24-\eta}$ with fixed small $\eta>0$, suitable deletions have a repair with maximum error $O(n\min(r,\sqrt{r\log n}))$ and root mean square error $(\sqrt{2/45}+o(1))n\sqrt r$. The latter is sharp under small mean square movement.
- In the same range, arbitrary deletions admit repairs with root mean square movement $O(n^{1/2-c})$ for some $c>0$. For every repair with this movement bound, $I(P)$ is comparable to $n^3$ times the Wiener norm of the signed set of deleted symbols.

These constructions differ from [prescribing one distance on almost every pair](../intervals/near/) and [prescribing the distances at almost all shifts independently](../independent/), which leave some very large errors. None of these results places every pair in the two-value window required for equality.

## Verification

The [ancillary instructions](ancillary.txt) give reproduction steps and the scope of the tests. In a checkout, use the commands below from this directory.

```sh
for check in transport repair profiles boundaries ties weighted
do
    python3 -B "checks/$check.py"
done
python3 -B package.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true DeletionCheck.lean
```

The finite tests check the normalizations and cut identities, verify complete Latin repairs at orders 1, 22, 40, 61, 88, 92 and 98, and exercise an exact tie where the wrong boundary convention blocks a required flow. These examples illustrate the algorithm. They do not provide new attainment certificates.

The [Lean dependency check](lean/DeletionCheck.lean) reports on 36 statements, including the earlier equality criterion, the comparison of finite systems of cuts, the one-deletion centering inequality, the error decomposition, the flow counts, the Latin conclusion from a proper coloring, and the scalar estimate for the weighted transfers. The analytic estimates, existence arguments and full asymptotic theorems remain mathematical proofs in the paper. No formal resolution of the unrestricted question is claimed.

## Credits and status

Nazeeh Abdul-Hadi. Unrefereed manuscript, December 2026. The conjecture and original bound are due to [Xia, Gomes, Selman and Szeider](https://arxiv.org/abs/2603.08322v2). Earlier results, including the comparison of different orders and the use of rank intervals and flows, are credited in the [bibliography](references.tex). OpenAI Codex assisted with the proof, programming, formalization, exposition and checks. A separate automated reviewer found the shorter pairwise independence argument used in the sharp bound. The automated reviews were limited in scope and do not constitute external peer review.
