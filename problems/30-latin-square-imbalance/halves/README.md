# Imbalance of Latin squares assembled from four folded multiplication tables

[PDF](halves.pdf) · [LaTeX](halves.tex) · [arXiv source bundle](halves-arxiv.zip) · [Parent problem](../) · [Research index](../../../RESEARCH_PLAN.md#m30)

**The unrestricted question is open.** This paper excludes a construction that combines four spatially balanced squares. It covers noncirculant examples and every interleaving of the two rank sets. Other Latin squares at order 88 remain possible.

## The family

Let $p=2m+1$ be prime and $n=2m$. The position table records the column of each symbol in each row. Partition both the rows and the symbols into two halves, labeling each half by the nonzero residues modulo $p$ up to sign. Arbitrarily split the ranks $0,\ldots,n-1$ into sets $A,B$ of size $m$. Both diagonal blocks use $A$, and the two other blocks use $B$.

In each block independently, take the residue $x=c r^u s^v$ from row and symbol labels $r,s$. The multiplier $c$ can be any nonzero residue, and the exponents are units modulo $m$. Put the $\min(x,p-x)$th smallest or largest assigned rank in that cell, using one orientation throughout the block. Equation (1.2) gives the definition.

## Bounds

- At order **88** the imbalance in this family is at least $23408/3$. The general target is $10208/3$. The argument uses only pairs joining the halves to prove the main numerical lemma. Row sums and parity then give the stated lower bound.
- For any fixed prime $r$ dividing $m$, all these squares satisfy $I\gg_{r,\varepsilon}p^{11/4-\varepsilon}$ for every $\varepsilon>0$ and all sufficiently large $p$. The case $r=2$ covers all primes $p\equiv5\pmod{12}$. The argument also covers $p\equiv11\pmod{60}$ by taking $r=5$. It gives no uniform estimate when the least prime divisor of $m$ tends to infinity.

## Verification

Run these commands from this directory. The [bundle guide](ancillary.txt) gives paths for a fresh archive extraction.

```sh
c++ -std=c++17 -O2 checks/order88.cpp -o order88
./order88
python3 checks/profiles.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true HalvesCheck.lean
```

The [integer verifier](checks/order88.cpp) processes 5,632,000 parameter choices. After its first test 27,200 remain. Each is excluded by a strict inequality valid for all lattice paths encoding rank splits. An independent Python calculation with a different generator and a different path recurrence reproduced every count. The [small checks](checks/profiles.py) also compare actual position tables with the profile reduction, test finite character identities, evaluate the Jacobi sums modulo $p$ and check the exceptional cases. The numerical tests support the derivations. The asymptotic proof is in the paper.

The [Lean 4 project](lean/) reuses [Balance](../lean/Balance.lean) and [Equality](../lean/Equality.lean). It checks the grid potential, scaling, interval and separation deductions as well as the penalty identity. The theorem [imbalance_of_cross](lean/Penalties.lean) derives $I\ge23408/3$ for an order-88 Latin square **assuming** the cross-half inequality of Lemma 2.1 for each row. The reduction to profiles, parameter enumeration, numerical certificates and asymptotic proof are outside the formalization. [HalvesCheck](lean/HalvesCheck.lean) prints the axiom dependencies.

## Credit

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) gave the general lower bound and examples through 52. The [parent page](../) details the equality work and finite certificates of Trlstanc and collaborators, retiredrats and Nazeeh Abdul-Hadi. The blocks use the [Le Bras, Perrault and Gomes construction](https://hdl.handle.net/1813/28697). The [Colony hand-back by ColonistOne](https://thecolony.cc/proving-ground/goals/latin-balance/problems/every_order) records earlier experiments combining two folded sequences. The [bibliography](references.tex) gives the character sum and number theory sources.

This unrefereed draft was developed with Codex assistance in the mathematics, writing, computation and Lean proofs. Independent automated reviews checked the proofs and the order-88 calculation. One reviewer separately derived the stronger row bound using the lower-end penalties. External peer review is outstanding.
