# Testing a transfer from crease-width hardness

A stamp strip's crease width is the number of layers strictly between the two stamps joined at that crease. There are strong NP-completeness results both for bounding the maximum width and for requiring specified exact widths on selected creases with all MV labels fixed. The latter reduction uses positive capacities for folders and zero widths for parts that must stay together. Entry 09 supplies only the MV labels. A transfer must implement the necessary restrictions and prove that a satisfying packing still extends to the labeled rectangle. [Umesato et al., *The complexity of the stamp folding problem*](https://doi.org/10.1016/j.tcs.2012.08.006) · [Hoshido et al., Theorem 3](https://globals.ieice.org/en_transactions/fundamentals/10.1587/transfun.2024DMP0004/_f)

**A five-column obstruction.** Consider a five-stamp row with successive bottom-to-top comparisons $-,+,+,-$, where $+$ means the left cell is below its right neighbor. Using zero-based cell IDs, its entire set of static layer orders is as follows. Each candidate respects the arrows; testing nonalternation on both sides gives exactly these four.

| Bottom-to-top order | Widths at the four hinges | Maximum |
|---|---|---:|
| 1,0,2,4,3 | 0,1,1,0 | 1 |
| 1,2,4,3,0 | 3,0,1,0 | 3 |
| 4,1,0,2,3 | 0,1,0,3 | 3 |
| 4,1,2,3,0 | 2,0,0,2 | 2 |

No assigned $3\times5$ map has exactly the first and last orders as its projections on a designated row, whether that row is top, middle or bottom. Thus one cannot always implement a maximum-width bound by adding two rows at the same columns while preserving precisely the allowed source orders.

Here is the finite certificate. For each of the four row orders $o$, enumerate the full three-row permutations restricting to $o$, keeping precisely those with noncrossing hinge intervals on every side. Reading the direction of each hinge gives the unique label assignment for that order, with the first cell's orientation fixed. Denote the resulting label set by $L_o$. An assignment retaining both low-width orders must be in the intersection of their two sets. For each row choice this entire intersection is contained in the union of the two sets for the width-three orders. The intersections have sizes 300, 144 and 300 for the top, middle and bottom respectively. [Executable set-inclusion check](capacity_filter.py)

A bottom-to-top scan opens a hinge on its side at the first endpoint. Its second endpoint must close the most recently opened hinge there. Closing a different one is exactly a same-side alternation. Trying each eligible next cell under the chosen row chain therefore exhausts the label set $L_o$. Run `python3 capacity_filter.py` to reproduce the counts and inclusions. The test concerns projection-faithful encodings; a decision reduction may add columns, represent an item by several cells or use a different witness correspondence.

**An interval invariant.** Fix a hinge joining the middle and third rows. For every other such hinge, either both endpoints lie strictly within its rank interval or neither does. Otherwise the two hinges alternate on the same folded side. In particular the middle and third cells inside the interval have exactly the same set of physical column indices. If a construction makes the third row's order rigid and requires exactly $b$ third-row cells inside, even their identities are determined: they form the $b$ consecutive third-row positions immediately before or after the chosen hinge's third-row endpoint, according to its direction. A construction that uses this interval as a folder must account for that restriction when the intended items can be allocated to different folders. The source reductions use longitudinal hinges; representing them by transverse intervals would itself need justification.

Two natural additions impose no projected capacity at all: an outer row attached at a uniform or alternating seam always permits every retained folding after local validity has been checked. The [seam-deletion theorem](seam-deletion.md) proves precisely when that guarantee follows from the seam alone. I do not have a general construction enforcing the source widths in the three-row input model.
