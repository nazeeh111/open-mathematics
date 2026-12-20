# Hermitian matrix pencils and inertia on strong graph powers

[Paper](main.pdf) · [LaTeX](main.tex) · [Source and test program](arxiv.tar.gz)

How well can the inertia bound on independent sets work if a weighted adjacency matrix on the strong power is built one letter at a time? The paper studies

```math
H_0=0,\qquad H_j=H_{j-1}\otimes B+I\otimes A_j.
```

All matrices in the recursion are Hermitian. The matrix $B$ is fixed and supported on the diagonal and edges of $G$. Each $A_j$ has zero diagonal and is supported on the edges. The additive terms may depend on both $j$ and the terminal length. Write $\iota(H)$ for the smaller of the numbers of nonnegative and nonpositive eigenvalues, counted with multiplicity.

**Theorem 1.1.** For $B=W$ of unit diagonal, the limit of the $n$th root of the minimum of $\iota(H_n)$ over all additive terms equals

```math
 J(W)=\inf_{p\ge0}\ \sum_{s_i(W)>0}s_i(W)^p,
```

where $s_i$ are the singular values. Optimizing over fixed $B$ gives the infimum of $J(W)$ over supported unit-diagonal $W$.

**Theorem 1.2.** On $C_{2a+1}$ for $a\ge2$, single letters give $a+1$. Taking the infimum over fixed block sizes gives $(2a+1)/2$ per letter. For $C_7$ these are 4 and $7/2$. Both exceed the [Lovász bound](https://doi.org/10.1109/TIT.1979.1055985). The result rules out improving that upper bound by the specified recursions. The unrestricted inertia problem and the exact [capacity](../) remain open.

**Theorem 1.3.** The leading matrix may now change at every position and with the terminal length. When all diagonal entries have a common strict sign, divide its norm by the smallest absolute diagonal entry. If this ratio stays bounded within the array of matrices, the fixed-coefficient optimum cannot be improved. Each array may have its own bound. On the odd cycles the single-letter result also holds with only a bound on the ratio of the largest and smallest absolute diagonal entries. In particular, unit-diagonal coefficients can have arbitrarily large edge weights. The fixed-block conclusion uses the stronger norm hypothesis at each block size.

The proof counts positive descendants of each eigenvalue, then gives a determinant inequality for supported block matrices using the submodular index coding bound. It builds on [Blasiak, Kleinberg and Lubetzky](https://arxiv.org/abs/1004.1379), [Bukh and Cox](https://arxiv.org/abs/1802.00476) and work on [inertia bounds for graph powers](https://arxiv.org/abs/2611.24865v2). The manuscript gives precise attributions. OpenAI Codex assisted with the mathematical work, checks and writing. A separate Codex review suggested the induction in (5) to handle different starting eigenvalues. The first internal review record is `e3097ae5c4120351f8d549cf55ff7cf2a12e5fb6a9d5118516bc1c38c4b9b0cf`. A second independent Codex review of the varying coefficients clarified the quantifier on the bound and contributed the cancellation test. Its local record after revision is `eff9ee61fea4b0a1974412d889d6e12aa5f3b222b6aecab7a68b6db21d6c68bf`. The next open cases include coefficients with no bound on diagonal ratios and matrices outside the recursion.

## Reproduce the checks

From the parent problem directory with Python 3.11 or later, use

```sh
python3 -IB pencils/check.py
python3 -IB package.py pencils
```

The [test program](check.py) uses exact arithmetic to compare six full matrices with the recursive spectra, follow 486 expanding paths and check 7,290 counts of positive descendants. It verifies 36 determinant inequalities and includes a matrix with a forbidden chord as a negative control. The universal statements are proved in the paper. The numerical examples check the calculations in those proofs.

The additional tests use three changing sequences with both terminal signs, 2,520 interleaved paths and 100 large-edge comparisons. A nine-level seven-cycle test has 17,294,403 paths that end at the same negative eigenvalue. The positive, zero and negative multiplicities are 11,529,603, 1 and 28,824,003. The program reproduces the spectrum under both signed rescalings.

The package command builds the source archive, extracts it and runs pdfLaTeX three times. Inside the unpacked archive the test command is `python3 -IB anc/check.py`. The thirteen pages of the PDF were visually checked.
