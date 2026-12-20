# Independent distances at almost all shifts of a permutation

[Paper](independent.pdf) · [LaTeX](independent.tex) · [arXiv source archive](independent-arxiv.zip) · [Parent problem](../) · [Research index](../../../RESEARCH_PLAN.md#m30)

**The unrestricted attainment question remains open.** Theorem 1.1 lets one choose almost all cyclic distances separately. The construction leaves a specific shift with a large error.

## The theorem

For every fixed $\varepsilon>0$, for all sufficiently large $n$, there is a set $S$ of at least $(1-\varepsilon)n/2$ shifts strictly between zero and $n/2$. Fix this set first. At each $s\in S$ choose any even integer $d_s$ within $c_\varepsilon n$ of $n(n+1)/3$, independently of the other choices. A single permutation $p$ of $0,\ldots,n-1$ then realizes every choice simultaneously,

$$
\sum_x |p(x+s\bmod n)-p(x)|=d_s \qquad (s\in S).
$$

For $P(i,u)=p(i+u\bmod n)$ each chosen shift gives the ordinary distances for $n$ unordered row pairs. When $n\equiv1\pmod3$, one may assign either required endpoint to each chosen shift. This allows at least $2^{(1/2-o(1))n}$ distinct profiles that meet the equality condition on the selected shifts.

[Previous work](../intervals/) prescribed independent endpoints on $n/3-O(1)$ shifts up to sign, or values shared across residue classes on almost all shifts. The new proof supplies independence at density tending to one. Its error on an omitted shift can be of order $n^2$. In particular the period $b$ in Section 5 satisfies $d_p(b)/n^2\le 2/b+2\beta+o(1)$, far below the required value for the parameters in the proof.

## Why independence is possible

The proof first uses balanced row and column signs on a square grid. A digit construction and rank insertions give a starting permutation with the required distance on whole residue classes. Moving three ranks across the ends of the order allows individual changes to be found by triangular integer equations. A hypergraph matching assigns ranks without repetitions. The proof includes the assignment argument, the integer conditions it needs and the completion of the remaining intervals.

## Checks and formal coverage

Run the following commands in this directory. The [archive instructions](ancillary.txt) give the paths in an extracted bundle.

```sh
python3 -B checks/templates.py
python3 -B checks/baseline.py
python3 -B checks/calibrate.py
python3 -B checks/response.py
python3 -B checks/layers.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true IndependentCheck.lean
```

The [checks](checks/) compare the formulas with actual permutations. The calibration program uses arithmetic progressions to store and check permutations of 45-digit orders. It verifies both the rank and position partitions, then sums the ordinary absolute differences without floating point. The layered checks compare the predictions with direct distances and test the two leading coefficients and their predecessors. These are component tests. None requires instantiating the very large thresholds in the assignment lemma.

The [Lean project](lean/) imports the earlier cyclic realization and insertion identities. It verifies integer solvability and the two-coordinate argument for the triangular equations, the signed distance change and three-rank rotation identities, the implication from the signed equations to the specified distances of an actual Latin square, and several arithmetic steps. [IndependentCheck](lean/IndependentCheck.lean) prints 22 dependency reports. The matching proof, the full template and layer construction, and the asymptotic theorem remain outside Lean.

## Credit

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) proved the lower bound and supplied the examples through 52. The [problem page](../) gives the prior equality work and certificates of Trlstanc and contributors, retiredrats and Nazeeh Abdul-Hadi. The reference permutation adapts the insertion argument of [Prescribed row distances and column intervals in Latin squares](../intervals/intervals.pdf). The [assignment proof](labels.tex) uses [Kahn's edge coloring theorem](https://doi.org/10.1006/jcta.1996.0001) and [McDiarmid's bounded differences inequality](https://doi.org/10.1017/CBO9781107359949.008).

This unrefereed manuscript was developed with Codex assistance in the mathematics, writing, verification programs and Lean proofs. Three independent automated reviews examined the reference construction, assignment lemma and final argument. They supplied the two small test permutations in the calibration program and identified the need to state the integrality of the right sides explicitly. External peer review is outstanding.
