# Changing the first column in Latin squares of minimum imbalance

[Paper](rotations.pdf) · [LaTeX](rotations.tex) · [arXiv source bundle](rotations-arxiv.zip) · [Parent problem](../) · [Research index](../../../RESEARCH_PLAN.md#m30)

**The existence question remains open.** Fix a Latin square and a circular arrangement of its columns. Choosing a first column gives a linear order. Write $t$ for the number of these choices with $I=4n(n-1)/9$, always using ordinary distances. The results below apply when $n\equiv1\pmod3$.

- For **any Latin square**, three consecutive choices cannot all attain once $n\ge7$. Two consecutive choices are possible at order seven. For large $n$, at most $n/2+(\pi/\sqrt6+o(1))\sqrt n$ choices attain.
- If the position table has the form $P(i,s)=p(i+s)$ over a finite abelian group, then $t=O(n(\log\log n/\log n)^{1/8})$. At prime orders $t=O(n^{4/5})$. The paper also gives bounds using the least prime divisor and the group exponent.
- A cut is stable if moving the first column to the end changes each distance by at most two. In the abelian case, if at least one choice attains and $n\ge10$, odd order allows at most one stable cut. At even order there are either none or two opposite each other.

All these conditions allow $t=1$. They leave the first uncovered order 88 unresolved. See the [other partial results](../intervals/) for constructions with exceptional pairs.

## Verification

Run pdfLaTeX three times with shell escape disabled on `rotations.tex` in a fresh extraction. To regenerate the source archive in this checkout run `python3 -B package.py`. The following commands work here or in `anc/rotations` inside the archive.

```sh
for file in checks/*.py
do
    python3 -B "$file" || exit 1
done
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true RotationCheck.lean
```

[Lean 4.19.0](lean/lean-toolchain) verifies [the three-rotation theorem](lean/SmallOrders.lean) for arbitrary Latin squares at every eligible order from seven, including both small cases. The theorem `Balance.Rotation.no_three` uses the original rational imbalance and actual rotated layouts. Further proofs cover the [Gram identity](lean/Origin.lean), [cycle-length inequality](lean/Progression.lean), [crossing bound](lean/RunSum.lean), and [algebraic elimination and integer comparison](lean/Circle.lean). The [audit](lean/RotationCheck.lean) uses the standard Lean foundations. The asymptotic and spectral estimates, the stable-cut proposition for abelian groups and the full Fourier arguments remain paper proofs.

[reflections.py](checks/reflections.py) is the finite computation in Proposition 3.3. The test tries 100, 1,014, 3,087 and 27,225 products of rank reflections at orders 10, 13, 16 and 19. The cycle test leaves 22, 528, 381 and 12,980 products respectively. None passes the distance test. [columns.py](checks/columns.py) independently enumerates the tight column patterns at 7 and 10. [origins.py](checks/origins.py) includes order one and all 576 order-four Latin squares. [convolution.py](checks/convolution.py) checks the identities with integers on cyclic and noncyclic groups. See [the ancillary guide](ancillary.txt).

## Credit

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) proved the lower bound and the cases through order 52. [Trlstanc and contributors](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d), [retiredrats](https://github.com/lefttosolve2/open-math-agents/pull/165795) and [Nazeeh Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/tree/9e370f9007efd167b4b3524d967d9963dfd6dd23/problems/30-latin-square-imbalance) provided the prior equality work, reductions and finite certificates. The [earlier credits](../README.md) give the detailed provenance. The cut estimate builds on those manuscripts. The bound involving the least prime divisor uses [Lam and Leung](https://doi.org/10.1006/jabr.1999.8089).

This unrefereed draft was developed with Codex assistance in the mathematics, writing, programs and Lean proofs. Independent automated reviews checked the arguments. A suggestion to make the stable-cut threshold explicit led to the wrap estimate and the finite checks. External peer review is outstanding.
