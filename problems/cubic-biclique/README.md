# Antiferromagnetic biclique maximization for cubic graphs

[Paper](paper.pdf) · [LaTeX](paper/main.tex) · [arXiv source bundle](arxiv.tar.gz) · [Verification](checks/README.md) · [Prior work](prior-work.md)

**Result in an unrefereed preprint, December 2026.** For every finite simple 3-regular graph $G$ and every finite real symmetric entrywise nonnegative matrix $H$ with exactly one positive eigenvalue counted with multiplicity,

$$
Z(G,H)^6 \le Z(K_{3,3},H)^{|V(G)|}.
$$

Here $Z$ sums the product of the interaction entries over all assignments of spins to vertices. The graph can be disconnected. The matrix may be singular and have zero entries, including zero rows. The empty graph has partition function one.

This is the degree-three restriction of [Sah, Sawhney, Stoner and Zhao, Conjecture 1.16](https://arxiv.org/pdf/1809.09462v3#page=7). If $H$ has rank greater than one there is a constant $0<\eta(H)<1$ such that each triangle costs a factor of $\eta(H)$ in the upper bound on $Z(G,H)$. Equation (3.5) gives the constant. Rank-one interactions give equality for every cubic graph. The preprint makes no claim for all regular degrees or for the general double-cover comparison.

## How the proof works

1. **Use one spin law.** A diagonal normalization writes $H_{ij}=c a_i a_j W(i,j)$ with $\mu_i=a_i^3$ a probability law and $W$ of row mean one. Congruence puts the entire positive spectrum in the constant direction. On $L^2(\mu)$ the kernel $A=1-W$ is positive semidefinite, with trace at most one.
2. **Control the four-cycle with a common neighbour.** Write $K$ for the normalized $K_{3,3}$ partition function and $s=\operatorname{tr} A^4$. The wheel's partition function is at most $1+(1+22/(3\sqrt3))s$, while $K\ge(1+3s)^2$. The decisive subtraction is $-A^2$ in the compressed second moment in (3.4). This gives the full local inequality, even far from rank one.
3. **Preserve the hypotheses under deletion.** The auxiliary bound allows arbitrary nonnegative measures off triangles. Whenever possible, delete a maximum-degree vertex whose neighbours will lie on no surviving triangle. The Sah–Sawhney–Stoner–Zhao path estimate handles edges leaving the neighbourhood. The wheel estimate handles edges inside it. An isolated $K_4$ is controlled by a cubic trace.
4. **Handle adjacent triangles together.** In the remaining components every vertex belongs to one triangle. Delete the two ends of an edge joining different triangles. If $k$ further edges join the surviving pairs, the old exponent of $K$ exceeds the new one by $(4-k)/36$ for each $k=0,1,2$. The proof uses the same function at the two ends of the deleted edge, exactly where the sign of $1-W$ applies.

Theorem 4.3 records the precise auxiliary statement. The cubic comparison follows by restoring the factor $c^{|E(G)|}$ on each side.

## What fails for irregular graphs

The [six-spin example of Kripner, Rozhoň, Šámal, Šindelář and Zámečník](https://hexagonmath.org/2610.00241v1) uses a triangle whose vertices have degrees 2, 3 and 4. The rank-one factors change the spin laws with the **original** degrees. All selected pendant edges vanish in the centred expansion, but those laws remain. The resulting trace $\operatorname{tr}(\Sigma_2\Sigma_3\Sigma_4)$ is negative. With a common degree the trace is $\operatorname{tr}(\Sigma_d^3)\ge0$. Section 5 and the [integer replay](checks/irregular.py) verify the reversal. This observation explains the earlier construction. The wheel bound supplies the nonperturbative step in the cubic proof.

## Contributions and verification

The paper is by Nazeeh Abdul-Hadi with substantial generative AI assistance in the proof, computations and drafting. The new argument combines the wheel estimate, the restriction on the remaining triangle measures and the adjacent-pair deletion. The path inequality and the irregular obstruction are credited to their original sources. Independent fresh-context AI reviews checked the derivations, and the exact calculations can be repeated from the files here. These checks carry no claim of external peer review or of absolute priority.
