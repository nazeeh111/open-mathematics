# The span of paired contacts

[Preprint](../vertical-span.pdf) · [LaTeX](../vertical-span.tex) · [arXiv source](../vertical-span-arxiv.tar.gz) · [Companion on general pairings](../axial-ends.pdf)

Take a convex fan of $m$ tetrahedra around a boundary edge. One outside path has its contacts on the end triangles. At each marked position a path has contacts on the two side faces of that position. We must visit each outside path as an interval. We can leave one contact unused whenever the interval ends the traversal.

If the first and last marks span $L$ positions inclusive, the minimum number of strict flips and the minimum number of additional tetrahedra are both $\max(0,L-2)$. The least loss of old tetrahedra is zero for $L\le2$ and $L-1$ otherwise. Figure 1 shows two marks forcing four flips. The formula applies in every realization of the prescribed convex fan.

For several paths the two objectives can conflict. With $k$ copies of the seven marks in Figure 5, the $3k$-path problem on $15k-3$ positions has exactly $k+1$ nondominated cost pairs. They are $(4k+t,7k-t)$ for integers $0\le t\le k$, counting additional and discarded tetrahedra. Theorem 7.1 explains a different obstacle. Making all contacts compulsory while keeping the specified bound on the next matching can block every proper subhull even though a free-end traversal exists.

## Reproduction

Run from this directory with assertions enabled and Python 3.10 or later. All four programs use only the standard library and the local modules.

```sh
python3 -B scan.py
python3 -B geometry.py
python3 -B audit.py
python3 -B deletions.py
lean -t0 -j1 -s 40000 -DwarningAsError=true VerticalSpan.lean
```

Use Lean 4.19.0 for the last command.

### Choosing a mesh

[scan.py](scan.py) implements the weighted recurrence of Table 1 with backpointers. Call `schedule(m, marked, q, cells, sections)` with a set of marked positions indexed from one, the path budget, and price lists of lengths $m$ and $m-1$. Its output is the minimum price with a set of missing sections. A missing section after position $i$ joins that position to $i+1$ in a common chamber.

```python
from scan import schedule
cost, removed = schedule(8, {2, 7}, 1, [0] * 8, [1] * 7)
assert cost == len(removed) == 4
```

The default tests compare the output to independent enumeration of all partitions and all subsets of cycle links through $m=8$. They verify 10,758 weighted optima and 68 nondominated witnesses on the repeated instances through $k=30$.

### Geometry and graph checks

[geometry.py](geometry.py) constructs the whole polytope with real two-cell attachments. The rational parameters in Proposition 6.2 are $\epsilon=1/(128H)$ and the added point at the closing pair has planar coordinates $-\epsilon(p_0+p_m)$. The general position family uses a small fixed-seed rational offset and checks all four-point signs. In the other family the equality of slopes is exact. It checks every marked set and every partition for $1\le m\le 5$, then each exhibited tradeoff on the 23- and 45-vertex examples. All 1,374 meshes on 128 point sets undergo volume, support and incidence tests, exact crossing checks for each flip, and a path check in the full dual. There are 48,134 cell pairs tested by adding weak separating planes. This last test requires a strict inequality somewhere at every nonshared vertex and therefore certifies exactly the intended intersection.

[audit.py](audit.py) independently enumerates the fan fillings through $m=5$ on moment-curve cores and cores with a planar rim. It branches on unsatisfied oriented triangles and checks completed lists by volume and pairwise separation. The contracted graphs are solved by endpoint search with a path budget. This gives 6,492 graph comparisons with the construction and the lower bounds.

| Fan size | Moment-curve fillings | Planar-rim fillings | Graphs |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 4 |
| 2 | 2 | 2 | 16 |
| 3 | 6 | 5 | 88 |
| 4 | 25 | 14 | 624 |
| 5 | 138 | 42 | 5,760 |

[deletions.py](deletions.py) fixes one filling on each of the 162 proper full-dimensional subhulls of the eight-site moment example. The interface on a general position subhull is unique. Thus every permissible exterior filling occurs in the full enumeration with this choice of interior. All 1,739 combinations of subhull and exterior yield 237 acyclic assignments. None preserves the budget even if every new adjacent pair entirely on new cells is free of the extra charge.

### Formal scope

[VerticalSpan.lean](VerticalSpan.lean) imports only `Std`. It uses no admitted steps, no additional axioms and no external evaluation oracle.

- `incident_optimum` proves that counting the first, third and later odd members of each run gives the minimum number of links covering all occupied chambers. Acyclicity separately requires a nonempty omitted set.
- `can_iff` proves the weighted decision recurrence for every list of nonnegative integer costs and both the path and price budgets. This is a semantic equivalence. It does not verify the Python implementation, its storage, or its running time.
- `repeated_losses` proves the lower bounds $4k$, $6k$ and $11k$ on section losses, cell losses and their sum on all valid section words of the repeated family under its run budget. In Lean, `repeated j` means $k=j+1$ copies. A four-state certificate checks both choices of section bit at every position. `chain` proves the potential inequality, and `repeated_bound` iterates it without a bound on the number of copies.

The nine axiom reports contain only standard Lean dependencies. The connection from the geometry to section words, the construction of paths, the lower bound on the number of cells over all fillings, and the deletion theorem use written proofs. These are restricted results. The original TOPP question remains open.

Nazeeh Abdul-Hadi directed the research and the requirements on geometry, endpoint data, verification and exposition. OpenAI Codex developed the arguments, programs, Lean proofs and manuscript.
