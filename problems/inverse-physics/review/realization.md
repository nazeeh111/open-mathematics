**Bounded pass** on packet `cd496719facdf42c74f6dd1efcd5bd66fc411cd5a75928aea476d1ff0d5f2e34`. I reviewed `BRIEF.md`, `work/menu-local.tex`, `work/menu-realize.tex`, and `work/menu-cost.tex`, taking the directional control corollary as given.

I found no material error in the downstream arguments.

- `menu-realize.tex` lines 35–69 establish exact polynomial moments and remove rigid-motion ambiguity. The second-moment slope differences are nonzero, and the cubic terms fix each eigenvector’s sign.
- Lines 73–94 preserve injectivity through the correction. The nonlinear remainder is uniform because the directions lie in a bounded finite-dimensional space and \(\lambda\) is fixed before \(t\) decreases.
- `menu-cost.tex` lines 17–33 preserve both fixed and adaptive query budgets. Lines 50–62 separate the noisy tail below \(0.25b_j\) from level \(j\) above \(0.9b_j\). Moment equality within each level suffices for the lower bounds.

One useful clarification at `menu-realize.tex` lines 90–94 would identify the precise source or argument for Fréchet differentiability into \(C(S)\) in both dimensions. I did not verify external references or the preceding annihilator theorem.
