# Adjacent horizons in the two-choice i.i.d. prophet inequality

**Historical version.** The [subsequent proof](../two-choice/) closes the gap below and proves a quantitative strict decrease at every two-choice horizon.

[Preprint](transfer.pdf) · [LaTeX](transfer.tex) · [Self-contained submission archive](arxiv.tar.gz) · [Status and sources](../status.md)

Let $r_n$ be the worst optimal online-to-prophet ratio over known i.i.d. nonnegative laws of positive finite mean with two selections.

| Shorter horizon | Result | Verification |
| --- | --- | --- |
| $2\le n\le 1000$ | $r_n>r_{n+1}$ | Exact policy and law bounds, including $r_2=1$ |
| $1001\le n<10^7$ | Unresolved here | Neither proof covers this interval |
| $n\ge10^7$ | $r_n-r_{n+1}\ge10^{-4}/(n+1)^2$ | Sections 2–6 and the rational control certificate |

## The transfer

Retain each offer independently with probability $n/(n+1)$ at the longer horizon. For a short compact minimizer this gives an upper bound on the next infimum. The interpolation in equation (3.1) charges a nonnegative loss at each decision. Its propagation weights depend on remaining time. The modified optimal policy and a continuous two-state comparison let us bound that time weight by a logarithmic functional of the inventory probabilities. The auxiliary bonuses in Section 6 bound this functional without knowing the optimizing law.

In the [calibrated dual](../ordered-cuts/calibrated-dual.md), apply the transfer to bounded finite-law approximants, then rebuild each comparator from the new Bellman prices. On a height $y>0$ the new layer is $n/(n+1)$ times its old probability. The pivot height scales by the same factor but the pivot word can change. The two conditional residuals on its [shared separator](../ordered-cuts/branch-separator.md) still sum to zero at each visited cell. The proof never requires either conditional residual to vanish separately.

This transformation can raise a single law's ratio. For probabilities $(2,1,2)/5$ at $(0,1,2)$ and four draws, the ratio is $950/997$. At five draws the transferred law has weights $(13,4,8)/25$ and ratio $1450316/1521285$, strictly larger. The [exact example](thinning_example.py) enumerates the prophet outcomes. This refutes a pointwise strengthening and gives no violation for the infima.

## Replay

Use Python 3 with assertions enabled. Only the proposal step of the finite sweep uses NumPy and SciPy. The recorded run used Python 3.12, NumPy 2.5.5 and SciPy 1.18.1.

```sh
python3 verify.py
python3 thinning_example.py
python3 bridge.py 3 1001
```

[verify.py](verify.py) reads [the integer table](witness.json). It checks 12,000 coverage cells and eleven logarithmic majorants. Its printed integers are upper bounds in millionths on the grid discrepancies before the finite-horizon and interpolation allowances. The largest is −136407, below the required −130000. Floating point suggests lines and logarithms. Integer inequalities or rational enclosures validate them.

[bridge.py](bridge.py) prints the horizon and two enclosing integers in units of $10^{-24}$. The bounds use a quantile policy for all laws and the Bellman optimum on a compact law approachable by ordinary laws. Every tangent, visit, power and reward bound used in the decision is checked with integers. Changes in the numerical solver can affect discovery. A failed check does not indicate a violation. Ranges can be split with one common horizon at each join. The replay covered all 999 values from 3 to 1001, checking consecutive bounds and $u_3<1$.

## Verification scope

Fresh internal reviewers examined the finite lag and error estimates, the logarithmic comparison and the checker. An early argument used an unjustified $z\le u$. Proposition 5.1 now integrates an explicit bound on $(z-u)_+$. A reviewer independently maximized over all 640 ordinates and checked both sides of the interpolant integral. The final proof defines $P$ directly as the rational lower enclosure. Independent rational checks of the small-horizon calculations included horizons 3 through 14. This is internal review, with no claim of external validation or priority.

[Transfer.lean](lean/Transfer.lean) checks the per-step interpolation inequality, propagation, a polynomial identity for the logarithmic derivative, cancellation and the scalar margin implication. It does not formalize the law optimization, the differential equations, the certificate programs or the full theorem. All five declarations use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The project pins Lean 4.19.0 and Mathlib. In `lean/`, run `lake update`, `lake exe cache get`, then `lake build`.

The archive contains the standalone AMS article and the two numerical scripts and table in `anc/`. Extract it, then run `pdflatex -no-shell-escape -halt-on-error transfer.tex` three times. The PDF was built this way in a fresh directory and all pages were inspected. No arXiv upload has been made.

## Remaining obstruction

The finite proof spends up to $230p$ in its final scaled comparison, where $p$ is the positive body probability. The logarithmic certificate also pays for the discrete approximation to its test function. These estimates do not close the intermediate interval. Replaying every horizon up to the cutoff would require processing about $10^{14}$ unforced cells before the numerical iterations. A useful improvement would bound the signed change in the visiting masses by retaining the correlation with the call drops in (3.1). For more slots the two-state logarithmic reduction itself is missing.

Nazeeh Abdul-Hadi selected ORdős 58, specified the model, prioritized all two-choice horizons and directed the verification and publication requirements. OpenAI Codex developed the arguments, computation, checks and manuscript.
