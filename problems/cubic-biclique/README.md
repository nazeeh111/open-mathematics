# Antiferromagnetic biclique maximization for cubic graphs

[Paper](paper.pdf) · [LaTeX](paper/main.tex) · [arXiv source bundle](arxiv.tar.gz) · [Lean 4 proof](lean/README.md) · [Exact checks](checks/README.md) · [Prior work](prior-work.md)

**Proved in an unrefereed preprint and verified in Lean 4, December 2026.** For every finite simple 3-regular graph $G$ and every finite real symmetric entrywise nonnegative matrix $H$ with exactly one positive eigenvalue counted with multiplicity,

$$
Z(G,H)^6 \le Z(K_{3,3},H)^{|V(G)|}.
$$

Here $Z$ sums the product of the interaction entries over all assignments of spins to vertices. The graph can be disconnected. The matrix may be singular and have zero entries, including zero rows. The empty graph has partition function one.

This is the degree-three restriction of [Sah, Sawhney, Stoner and Zhao, Conjecture 1.16](https://arxiv.org/pdf/1809.09462v3#page=7). If $H$ has rank greater than one there is a constant $0<\eta(H)<1$ such that each triangle costs a factor of $\eta(H)$ in the upper bound on $Z(G,H)$. Equation (3.5) gives the constant. Theorem 1.2 gives a stronger stability conclusion. Write $u(G)$ for the number of vertices in components other than $K_{3,3}$. For $\operatorname{rank}H>1$ there is a $0<\delta(H)<1$ with

$$
Z(G,H)\le\delta(H)^{u(G)} Z(K_{3,3},H)^{|V(G)|/6}.
$$

Consequently equality in the original bound holds exactly for disjoint unions of copies of $K_{3,3}$ when the rank is greater than one. Rank-one interactions give equality for every cubic graph. The preprint makes no claim for all regular degrees or for the general double-cover comparison.

Theorem 1.3 quantifies the dependence on the interaction. Set

$$
c(H)=\max_{x\ge0,\ \sum_i x_i^{3/2}=1} x^{\mathsf T}Hx,\qquad
\kappa(H)=Z(K_{3,3},H)/c(H)^9.
$$

Then $1\le\kappa(H)\le16$, with $\kappa(H)=1$ exactly at rank one. For higher rank the choice $\delta(H)=\kappa(H)^{-1/2^{30}}$ works. The cube forces every admissible $\delta(H)$ to be at least $\kappa(H)^{-7/48}$. Thus the optimal exponential rate is comparable to $\log\kappa(H)$ with absolute constants, uniformly over the number of spins.

## How the proof works

1. **Use one spin law.** A diagonal normalization writes $H_{ij}=c a_i a_j W(i,j)$ with $\mu_i=a_i^3$ a probability law and $W$ of row mean one. Congruence puts the entire positive spectrum in the constant direction. On $L^2(\mu)$ the kernel $A=1-W$ is positive semidefinite, with trace at most one.
2. **Control the four-cycle with a common neighbour.** Write $K$ for the normalized $K_{3,3}$ partition function and $s=\operatorname{tr} A^4$. The wheel's partition function is at most $1+(1+22/(3\sqrt3))s$, while $K\ge(1+3s)^2$. The decisive subtraction is $-A^2$ in the compressed second moment in (3.4). This gives the full local inequality, even far from rank one.
3. **Preserve the hypotheses under deletion.** The auxiliary bound allows arbitrary nonnegative measures off triangles. Whenever possible, delete a maximum-degree vertex whose neighbours will lie on no surviving triangle. The Sah–Sawhney–Stoner–Zhao path estimate handles edges leaving the neighbourhood. The wheel estimate handles edges inside it. An isolated $K_4$ is controlled by a cubic trace.
4. **Handle adjacent triangles together.** In the remaining components every vertex belongs to one triangle. Delete the two ends of an edge joining different triangles. If $k$ further edges join the surviving pairs, the old exponent of $K$ exceeds the new one by $(4-k)/36$ for each $k=0,1,2$. The proof uses the same function at the two ends of the deleted edge, exactly where the sign of $1-W$ applies.
5. **Detect a loss away from triangles.** In a region free of triangles, condition successively at two vertices at distance two. Two of the Hölder factors measure whether the spins of two vertices on the same side of $K_{3,3}$ are independent. The joint kernel is a Gram matrix. Its diagonal triples force proportional rows of the interaction if independence holds. Choosing pairs in order and protecting the radius-four ball of each later centre gives the stability bound.
6. **Quantify the dependence.** Test the centred joint density against $A^2$. A scalar inequality handles the weighting by the triple common-neighbour sum even when that sum vanishes. This gives $1-\rho\ge s/(150\cdot39^2)$ for the factor in (5.1). Two applications of Cauchy–Schwarz on the cube give the converse estimate.

Theorem 4.3 records the precise auxiliary statement. The cubic comparison follows by restoring the factor $c^{|E(G)|}$ on each side.

## What fails for irregular graphs

The [six-spin example of Kripner, Rozhoň, Šámal, Šindelář and Zámečník](https://hexagonmath.org/2610.00241v1) uses a triangle whose vertices have degrees 2, 3 and 4. The rank-one factors change the spin laws with the **original** degrees. All selected pendant edges vanish in the centred expansion, but those laws remain. The resulting trace $\operatorname{tr}(\Sigma_2\Sigma_3\Sigma_4)$ is negative. With a common degree the trace is $\operatorname{tr}(\Sigma_d^3)\ge0$. Section 6 and the [integer replay](checks/irregular.py) verify the reversal. This observation explains the earlier construction. The wheel bound supplies the nonperturbative step in the cubic proof.

## Machine verification

The [Lean 4 proof](lean/README.md) covers the cubic comparison, the triangle bound, stability and equality, and both directions of the quantitative estimate in Theorem 1.3. [Cubic.lean](lean/Cubic.lean) includes the formulation with Mathlib’s unordered edges on both sides. [Acceptance.lean](lean/Acceptance.lean) independently fixes the statement with the sums expanded. The [kernel replay](lean/verification.txt) uses only Lean’s standard axioms. The [irregular example](lean/Cubic/Irregular.lean) has its own formal check of the graph, inertia, partition sums, strict real-power comparison and integer excess for the scaled matrix $M=2^{17}H_{1/2}$. The [signed expansion](lean/Cubic/IrregularMechanism.lean) proves the mixed trace is negative for the original degrees and nonnegative at every common degree.

## Contributions and verification

The paper is by Nazeeh Abdul-Hadi with substantial generative AI assistance in the proof, computations, Lean formalization and drafting. The new argument combines the wheel estimate, the restriction on surviving triangle measures, the adjacent-pair deletion and the quantitative same-side test for stability. [Davies, Jenssen, Perkins and Roberts](https://arxiv.org/pdf/1704.07784v2#page=21) previously established stability for the cubic antiferromagnetic Potts model. The path inequality and the irregular obstruction are credited to their original sources. Independent fresh-context AI reviews checked the derivations, and the exact calculations can be repeated from the files here. These checks carry no claim of external peer review or of absolute priority.
