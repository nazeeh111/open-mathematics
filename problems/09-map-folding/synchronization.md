# A fixed three-row strip can propagate one of three layer orders arbitrarily far

For every $k\ge1$ there is one labeled $3\times(6k-1)$ rectangle containing $k$ copies of the [five-column betweenness pattern](betweenness.md). Every full folding induces the same local stack order on every copy. Each of the three possible local stack orders extends to exactly one full folding in the fixed bottom-to-top convention. Thus the entire rectangle has exactly three valid layer orders for all $k$. This synchronizes a ternary choice even when the end copies are arbitrarily far apart in the unfolded sheet.

## The separating column

Place the copies in columns $6j$ through $6j+4$, for $0\le j<k$. Column $6j+5$ is the spacer before the next copy, when there is one. Each spacer has the eight directed comparisons of the unchanged-orientation [equality connector](copy-search.md), with comparison signs `---++--+`. All input mountain–valley labels are thereby fixed.

For two adjacent blocks, exhaustive checking gives exactly three full orders on their eleven-column submap, one for each pair $(0,0),(1,1),(2,2)$ of local orders. The states refer to the three full stacks in the order displayed in [the five-column construction](betweenness.md). Deleting other columns preserves all comparisons and noncrossing constraints for these eleven columns. Hence adjacent blocks agree in any full order, which proves agreement all along the chain. Pairwise agreement alone does not prove that any particular state extends to every length.

## Witnesses at every length

The following tables specify one full stack per state at every length. A token such as $B3$ names the cell of row $B$ in local column 3. Bands run from bottom to top in the order shown. Within each band, groups are sorted in increasing or decreasing block index as indicated. Within a group, emit cells in token order. A starred token belonging to block $j$ participates in group $j+1$ of its band. Omit the three spacer cells in the final block, and retain a delayed token there even if its group index is $k$.

| State | Band | Group direction | Token order |
|---|---:|:---:|---|
| 0 | 1 | increasing | A1 A3 |
| 0 | 2 | decreasing | C5 B3 C1 B1 |
| 0 | 3 | increasing | B0 C0 B2 C2 C3 C4 B4 B5 |
| 0 | 4 | decreasing | A5 A4 A2 A0 |
| 1 | 1 | decreasing | A3 C5 B3 A1 C1 B1 |
| 1 | 2 | increasing | B0 C0 A0 A5\* A4\* B2 C2 C3 C4 A2 B4 B5 |
| 2 | 1 | decreasing | C5 A3 B3 C1 A1 B1 |
| 2 | 2 | increasing | B0 A0 A5\* A4\* C0 B2 A2 C2 C3 C4 B4 B5 |

Each row/column type occurs exactly once per state. The sort key is the band, then $\pm(j+d)$ with one sign for the whole band and $d\in\{0,1\}$, then the token slot. Distinct cells have distinct keys. Restricting the witness to any single five-column block gives the indicated local stack: comparing two cells in that block cancels their common $j$ in every within-band comparison.

**Why eight block counts suffice for verification.** A wrong hinge direction involves two cells. An alternating pair of hinges involves four. Their occupied physical block indices therefore have at most four distinct values. Translate the smallest to zero and replace each positive gap between successive occupied indices by its minimum with two. The largest new index is at most six. A gap of one stays one; two indices at distance at least two remain at distance at least two. Accordingly every comparison, including equality, between group indices $j+d$ is preserved. Band, sign and slot are unchanged, so the new four cells have the same relative layer order. The six-column period preserves sides and hinge directions. A hinge crossing a block boundary still joins consecutive blocks. Include one extra final block whenever needed so that every selected spacer exists. All selected cells and hinges now lie in a chain of at most eight blocks.

Thus any violation in any chain would appear at one of the eight checked lengths. The [checker](sync_chain.py) verifies all hinge directions and every same-side hinge pair for all three templates at each of those lengths. It also exhausts the two-block local relation by extending each of the nine pairs of possible local stacks. The [Lean proof](lean/CopyCompression.lean) verifies the comparison-preserving compression of up to four sampled indices, including offsets, ties and gap bounds. The periodic template and connector census are independently checkable finite parts of the written proof.

## Why there are no additional full orders

For $k\ge2$, any two **consecutive ranks** in a template lie together in at least one of the eleven-column windows consisting of two blocks and their intervening spacer. The checker verifies this for $2\le k\le8$. Here is why this finite check extends to all lengths.

Suppose a consecutive pair in a length $k\ge9$ template has no common window. Choose an interior block index at distance at least two from the block indices of both cells. There are $k-2\ge7$ interior indices, and at most six indices have distance at most one from either cell. Delete that block together with its spacer, shifting later indices down by one. All other cell types still occur in exactly the corresponding smaller template, including the truncated final block. The comparison of either chosen cell with any other retained cell is preserved: within one band the only concern is a comparison across the deleted index. In that case the two physical block indices differ by at least three, and after deletion differ by at least two, so offsets zero and one cannot introduce a tie or a reversal. Therefore the chosen cells are still consecutive. Their common-window status is also unchanged. Each gadget cell belongs to the windows with that block as an endpoint (when present), and each spacer belongs only to the window it joins. Removing an interior block away from both cells neither changes a boundary status nor creates adjacency between their blocks. This would give a smaller counterexample. Iteration contradicts the checks through eight.

Now take any valid full order. Its common local state fixes the entire order on each eleven-column window, since the two-block table has exactly one witness for that state. Those windows fix every comparison between consecutive ranks of the corresponding template. Transitivity therefore fixes the full order. The one-block case is the original three-stack enumeration.

Run `python3 sync_chain.py` for the finite verification. For example, `python3 sync_chain.py --emit 5 2` emits and checks the complete 87-cell state-2 witness.

The construction carries one choice to many occurrences along the same physical chain. A hardness reduction for arbitrary constraints would still need to route several independent choices to the required tests and show that all satisfying choices extend simultaneously. An algorithm that decides only the possible states of this chain does not decide general map folding.
