# When the upper seam alone permits row deletion

Let $s$ be the length-$n$ sequence of labels on the horizontal hinges between the top and middle rows. Call $s$ *universally removable* if, for every completion of the other labels satisfying Maekawa's local condition, the full map folds exactly when the lower two-row strip folds.

**Theorem.** The universally removable words are exactly the constant words and the strictly alternating words. In those cases every valid order of the lower strip extends to a full order (with the original induced layer orientation). For every other seam word there is a locally valid completion where both two-row strips fold separately and the full grid has a directed cycle. By reflection the same result holds for the lower seam.

## Extending a witness

Restriction preserves all retained constraints. For a constant upper seam, the [boundary padding lemma](hardness.md#adding-an-outer-row-preserves-the-answer) inserts each top cell next to its middle partner. Local Maekawa makes the longitudinal comparisons agree between rows. The within-pair orders alternate, nesting each copied longitudinal hinge with its original.

Now suppose $s$ is alternating. The face normal reverses at every column, so every transverse hinge on this seam points in the same layer direction. At each interior vertex on it, opposite seam labels force the two longitudinal labels to agree by the odd mountain count. The row parity then makes the longitudinal layer directions in the top row the reverses of the middle row's.

Take a valid lower-strip order. If the top cells must be above their partners, append the top cells in the reverse of the order of the middle cells. If they must be below, prepend the same reversed list. Reversal respects all required top-row comparisons and preserves nonalternation between its longitudinal hinges. Each of these hinges is disjoint in rank from every retained longitudinal hinge. The new transverse matching is nested because its two endpoint lists have opposite orders. It occupies the other transverse side from the retained seam. This supplies a valid full stack. A linear local check and Morgan's two-row decision algorithm consequently give an $O(n^9)$ recognizer whenever either seam is constant or alternating. [Morgan, §§1.1.3 and 4](https://erikdemaine.org/theses/tmorgan.pdf)

## Every other seam admits an obstruction

Use zero-based row-major numbering and 0 for mountain, 1 for valley. The $3\times3$ seed `100010100001` in [repository hinge order](README.md#propagating-every-comparison-on-four-endpoints) has upper seam 001. All four vertices satisfy the local condition. The arrows around its perimeter force

$$
0<3<6<7<8<5<2<1<0.
$$

Nevertheless the upper strip folds in order $(4,5,2,1,0,3)$ and the lower in order $(4,3,6,7,8,5)$. The upper vertex word (the minority-crease directions) is NE. The row orders and the cycle use the same fixed orientation.

In a word which is neither constant nor alternating, some consecutive pair of transitions changes from equality to inequality or conversely. The corresponding triple of labels is 001, 100, 110 or 011. Embed the seed at that position, reflecting in the horizontal coordinate and/or complementing all labels to match the triple. Reflection or complementation preserves local foldability and unfoldability. Changing the parity of the starting column may reverse all directed inequalities, which still gives a cycle. The transformed upper strip contains just one E or W vertex. Call that direction $D$.

Extend the lower two-row strip from this core to both ends. At each extension use the transposed boundary padding lemma: give the middle and bottom longitudinal hinges across the new boundary the same label, either mountain or valley, and complement the previous lower-seam label to obtain the new lower-seam label. Either choice of the common longitudinal label works. This preserves existence of a lower-strip order, including when adding a column on the left by reflection.

The new upper-seam label is prescribed by $s$. If the upper seam changes at this boundary, choose the common lower-strip joining label so that the minority direction of the upper vertex is $D$. For E, take the western upper-seam label as the common joining label; for W, take its complement. Give the top rib the same label as the middle rib at a switch, and its complement at a nonswitch. The upper vertex then satisfies Maekawa, and at a nonswitch its type is N or S. The full upper word has no E or has no W, hence is foldable by Morgan's cone construction. The original perimeter cycle still prevents a full fold. [Morgan, §3.1](https://erikdemaine.org/theses/tmorgan.pdf)

[seam_deletion.py](seam_deletion.py) generates the labels and the embedded cycle for any mixed seam. Run `python3 seam_deletion.py 011001` for one instance or `python3 seam_deletion.py --check-through 8` to check local validity, upper switch directions, the constructed lower-strip witness, and the directed cycle for all mixed seam words through eight columns.

This theorem characterizes the guarantee available from the seam spelling alone. An individual assignment with any other spelling can still fold, and preprocessing that uses the other labels may recognize further removable rows.

The [Lean proof](lean/AlternatingSeam.lean) verifies the order-extension and restriction lemmas for a reversed boundary copy assigned to an unused transverse side. The MV-to-direction calculation and the full necessity construction are given above.
