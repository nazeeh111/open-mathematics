# Weighted exclusions through six interior edges

For every one of the 83,870 non-Hamiltonian triangle-free cubic
polyhedral graphs in McKay's catalogue through order 48, six extra
primal edges are insufficient to complete every triangular facet to
a four-clique. Thus each listed boundary type, and each of its stacking
descendants, requires at least seven interior edges in every vertex
tetrahedralization. The implication for descendants uses the
[mod-two filling and stacking argument](edge-budget.md).
The catalogue comprises all listed exceptions through order 48 by
[McKay's enumeration](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html).

| Order | Records | Excluded with budget six |
| ---: | ---: | ---: |
| 38 | 6 | 6 |
| 40 | 37 | 37 |
| 42 | 277 | 277 |
| 44 | 1,732 | 1,732 |
| 46 | 11,204 | 11,204 |
| 48 | 70,614 | 70,614 |

## Certificate inequality

Use only boundary triangles $F$ that currently have no fourth vertex
adjacent to all three vertices. For each such $F$, fix a nonnegative
integer weight $w_F$. For each possible fourth vertex $x$, assign
nonnegative integer gains to the missing edges from $x$ to $F$,
summing to $6w_F$. There are one, two or three such edges, and for
fixed $F$ a missing edge can occur for only one choice of $x$:
its endpoint outside $F$ determines $x$.

For a missing edge $e$, let $c_e$ be its total gain over all triangles.
A successful set of added edges completes at least one choice at each
uncovered triangle and so collects gain at least $6\sum_F w_F$.
For any budget $k$, if the sum of the largest $k$ capacities $c_e$ is
strictly smaller than that demand, no cover is possible. Every
comparison is an integer inequality.

For budget five, equal splitting of $6w_F$ among each apex's missing
spokes sufficed after adjusting facet weights. For budget six, a second
algorithm can set every $w_F=1$ and transfer individual integer units
between spokes of the same apex choice to reduce the largest
capacities. Each returned certificate can be checked directly without
assuming that either optimization procedure converges or is optimal.
The source reports any inconclusive records explicitly.

Lean 4.19 proves the finite gain aggregation and threshold inequality for all lists of facets and missing edges. Instantiating the threshold with the sixth-largest capacity gives the top-six expression above. The hash checks, gain extraction from the catalogue and verification of individual records run outside Lean. [Formal certificate theorem](../lean/FacetBudget.lean)

## Reproduce

Download the six files and validate the SHA-256 digests as in the
[catalogue instructions](README.md#reproduce-the-calculation).
From this directory, run the following commands with a C++17 compiler
and Python 3. The Python checker rebuilds the primal facets, reads
every input digest and certificate row, checks the gain constraint
for every apex, and checks the final strict capacity bound.

```sh
c++ -O3 -std=c++17 fast_budget.cpp -o fast_budget
for n in 38 40 42 44 46 48; do
    ./fast_budget "nonham${n}m4.pc" 6 "budget${n}.txt" || exit 1
    python3 fast_budget.py "nonham${n}m4.pc" "budget${n}.txt" "$n" 6 || exit 1
done
```

For budget five, replace both occurrences of 6 in the two commands
inside the loop with 5. The [exhaustive branching checker](edge_budget.py)
independently excludes all five-edge covers on all six order-38 records.
