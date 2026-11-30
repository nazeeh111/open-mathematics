# A fold need not admit a single stamp-strip trace

Consider a candidate reduction that chooses a Hamiltonian path in the cell-adjacency grid and retains the original rank order of all cells, requiring path hinges to form a valid one-row stamp folding. The stamp pages alternate along the chosen path. A $3\times5$ input has exactly one full map stack and no such path, even if the path is chosen separately for that input. This rules out a candidate generator that tries *all* such paths and filters genuine stamp orders for the remaining grid conditions.

The distinction matters when reading Jia and Mitani's two-row order-extension formulation. Their column serpentine visits the first column from top to bottom, the next from bottom to top, and so on. Section 4.3 and Algorithm 3 consider filtering genuine strip-lattice states. Definition 1 allows relaxed pseudo-folding states to violate strip-only noncrossing constraints. The counterexamples here concern the genuine strip requirement. They do not apply to enumeration that allows those violations. The paper studies two rows. [Jia and Mitani, §§3–5](https://doi.org/10.17654/0972555526022)

## A fixed serpentine path can fail already in two rows

Number the $2\times3$ grid by the paper's serpentine, with rows $(1,4,5)$ and $(2,3,6)$. Take the layer order $(5,6,3,4,1,2)$ and prescribe every hinge direction accordingly. Each consecutive pair is a grid hinge, so the assigned directions force this total order. On the first longitudinal map page the two hinges $(1,4)$ and $(2,3)$ have nested rank intervals $[3,4]$ and $[2,5]$, in zero-based layer ranks. On the other page $(4,5)$ and $(3,6)$ give $[0,3]$ and $[1,2]$. The three transverse hinges have disjoint intervals $[0,1],[2,3],[4,5]$. The stack is therefore valid.

On the one-row strip numbered $1,2,3,4,5,6$, hinges $(2,3)$ and $(4,5)$ share a page. Their rank intervals $[2,5]$ and $[0,3]$ alternate. Searching only genuine foldings of this strip misses the unique map stack, even if subsequent filtering checks every map constraint. The known polynomial-time algorithm for two-row maps uses a different representation. [Morgan, Chapter 4](https://erikdemaine.org/theses/tmorgan.pdf)

## All Hamiltonian paths can fail in three rows

The full label string is `0110110110011011000000` in repository hinge order (0 for mountain, 1 for valley). In zero-based row-major IDs the sole full stack, bottom to top, is

~~~text
14 9 4 3 8 7 12 10 11 6 5 13 0 1 2
~~~

The [exhaustive certificate](hamiltonian_trace.py) recursively emits every topological order by choosing a cell after all its directed predecessors. There are 57 orders. Direct interval tests for all four map pages leave exactly the displayed order. A separate search starts a simple path at every cell and extends along each grid adjacency to an unvisited cell. It retains complete paths with first cell ID smaller than last, giving 132 paths up to reversal. Reversal can at most exchange the page names and leaves the stamp crossing test invariant. For each path the checker assigns its edges alternately to the two stamp pages and finds a crossing. Run `python3 hamiltonian_trace.py` to verify both enumerations.

The [longitudinal algorithm](longitudinal-code.md) instead uses the three actual row paths with their natural longitudinal pages. It does not add any restriction from joining their ends into a single strip.
