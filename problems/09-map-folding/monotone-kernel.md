# A kernel for any three monotone rows on a column interval

Consider an unrestricted fully MV-labeled three-row grid. On an interval of $t$ consecutive columns, suppose the longitudinal arrows **within each row all point the same way**. Different rows may point in different directions. First check local Maekawa parity. This makes each transverse direction constant across a boundary when its two row directions are opposite, and alternating when the directions agree. Thus the directed pattern has period at most two, and the MV labels also repeat after two columns. Outside the interval the labels are arbitrary.

If $k=n-t$, recognition reduces in linear time to a grid of width at most **$13k+29$** with an explicit witness lift. The algorithm finds the runs from the original bit string. On locally valid inputs we may take $t$ to be the longest run; if no interval of at least two columns qualifies, take $k=n$. On locally invalid inputs local rejection suffices. Together with exact enumeration this yields $O(n)+O^*(45.845^{\min(n,13k+29)})$ time. In particular $k=O(\log n)$ gives polynomial time. The existing [$4k+3$ kernel](run-kernel.md) applies when the transverse directions order all three rows and adjacent rows run oppositely. The program selects the smallest available kernel.

The proof gives two further bounds. If the outer rows point the same way and the middle row points oppositely, but its ranks lie on the same side of both outer rows, the reduced width is at most $13k+4$. If some adjacent rows point the same way, the general bound $13k+29$ applies.

## Oppositely directed neighboring rows

The ranks within each row are strictly monotone as columns advance. For two adjacent rows pointing oppositely, all cells of the lower-ranked row in the run precede all cells of the upper-ranked row: the largest cell of the lower row and smallest cell of the upper row occur at the same physical end and their transverse hinge compares them. This uses the constant transverse direction on that seam.

It remains to treat the case where the middle row is wholly above or wholly below both outer rows. The two outer rows can interleave. Call a *row gap* the open interval of ranks between the row cells of two successive columns. An outside cell is in at most two row gaps, since the middle row is separate and each row is monotone. At most $6k$ physical boundaries have a row gap containing an outside cell.

Two consecutive gaps in row $A$ cannot both contain cells of row $C$ from the run. Otherwise take the nearest such cells below and above the middle $A$ cell, in rank order. They are successive $C$ cells in the run because $C$ is monotone. The hinge between them encloses exactly one $A$ cell of the run. That interior $A$ cell has both longitudinal pages incident, so its hinge on the same page would cross the $C$ hinge. The same argument exchanges $A,C$.

There are $t-3$ internal boundary indices at which we could remove the two incident cells of a row while preserving its two end cells. If $t>12k+4$, two consecutive such indices, say $j,j+1$, are both free of outside cells on every row: at most $6k$ marked indices can separate at most $6k+1$ isolated unmarked ones. In each outer row choose one of those two gaps that also contains no cell of the other outer row. The middle row can use either gap. Delete the two incident cells independently in each row.

For the longitudinal pages, perform the three shortcuts in succession. The empty middle gap stays empty when vertices are removed. The [shortcut lemma](run-kernel.md#why-a-run-can-be-shortened) preserves noncrossing at each replacement, including against shortcuts already installed. Each row loses two consecutive cells, so inherited longitudinal pages keep their names. Now rebuild the transverse hinges. Only the new column at index $j$ can use original cells from different columns, namely $j$ and $j+2$. In each row no outside rank lies between those two cells, so every newly paired endpoint has the same comparison with each outside transverse endpoint as the old endpoint at $j$. Within each transverse page of the run, the two row lists are separate and traverse their physical indices in opposite rank directions. Thus all new rungs on that page nest and respect their directions. This proves a valid fold of the canonical two-column shortening.

Expansion uses the odd-copy construction of the [$4k+3$ proof](run-kernel.md#lifting-a-witness). It only needs opposite longitudinal directions in adjacent rows. Repeating deletion down to at most $12k+4$ run columns gives the stated $13k+4$ total.

## Adjacent rows with equal directions

Reverse all ranks if needed when discussing two rows pointing the same way. At a boundary where both point toward increasing column, the transverse order of the pair reverses. The largest of their two left ranks is connected by its forward row hinge to the smallest of their two right ranks. Thus these two rows, restricted to the run, consist of successive two-cell packets, one per column. With both directions reversed the physical order of packets reverses as well.

For counting windows, reserve the first and last columns of the run and regard their six cells as outside. On the remaining $s=t-2$ columns we have the following rank structure.

* **Exactly two adjacent row directions agree.** For example, rows $A,B$ form a sequence of packets, while $C$ traverses its row oppositely to $B$. The entire $C$ row of the run lies on one side of the $B$ row. Every interior $A$ cell has a $B$ cell from an earlier packet below it and a $B$ cell from a later packet above it. Hence the interior $A,B$ packets are wholly on the $B$ side of the $C$ row. There are two disjoint ranges in the restricted order, one consisting of two-cell packets and one of single $C$ cells. Their physical column directions are opposite. The case of $B,C$ packets is obtained by reflection.
* **All three directions agree.** Suppose they point right. Every cell of column $i$ precedes $B_{i+1}$, which precedes every cell of column $i+2$, by the two-row argument. If an internal boundary had a cell $x$ of column $i+1$ below a cell $y$ of column $i$, the hinge ending at $y$ from column $i-1$ and the hinge starting at $x$ toward column $i+2$ would alternate. Their remote endpoints lie below $x$ and above $y$, respectively, and both boundaries use the same page. Thus the interior columns are successive three-cell packets. Leftward arrows give the reversed physical order.

Call each resulting sequence of packets a band. Within a band, the row order in a packet reverses at the next column: otherwise two same-page hinges between those separated packets alternate. Each band visits all $s$ interior indices monotonically. Other cells may still be interspersed in the full rank order.

## Synchronized windows and expansion

There are $q=3k+6$ outside or reserved cells. Partition the interior indices into disjoint physical windows of four columns, ignoring a leftover suffix. Each window gives one rank span per band, from its lowest to highest cell. All such spans for disjoint windows or different bands are disjoint. A single outside or reserved cell can spoil at most one physical window in total. When $t\ge12k+30$, $\lfloor(t-2)/4\rfloor>q$, so some **one physical window** is clean in every band simultaneously.

Delete its middle two columns. In each band, the first and fourth packets have opposite row order. The replacement longitudinal hinges therefore nest. Any other surviving hinge on their page has no endpoint in that clean span: the other cells were deleted, and each surviving cell there is an endpoint of one of the replacements. Hinges in different bands use disjoint spans. Transverse hinges retain their old positions relative to all retained cells. As in the first kernel, period two makes the shortened label string independent of the chosen location. Repeat down to at most $12k+29$ run columns with the original parity.

For the inverse, the retained length $t'$ after shortening is either $12k+28$ or $12k+29$. Partition its interior into disjoint **two-column** windows. Since $\lfloor(t'-2)/2\rfloor>q$, some physical pair is simultaneously clean in every band of the supplied witness. In each band insert the required even number of new column packets in the rank gap between these two packets. Use that band's physical direction and reverse the row order at each new column. The program locates the common window from the actual ranks.

On the old seam page the replacement hinges occupy a clean span. Other old hinges on that page have no endpoints in it. On the other longitudinal page every added hinge lies wholly in the insertion gap. The joining intervals on either page are nested or disjoint because the packets are successive and reverse their row orders. Transverse hinges within a band stay inside individual packets. On an inter-band transverse page the two sequences traverse the columns in opposite rank directions, so their rungs nest. Each outside or reserved rung sees the inserted endpoints on the same sides as the endpoints of an old rung at this **same physical window**. Thus no outside crossing is introduced. This constructs the full order.

## Reproduction and limits

A map consisting entirely of a monotone run always folds. Group adjacent rows of equal direction into bands. List each band's packets in its physical row direction, alternating their row orders. Put the bands in any precedence order consistent with the transverse hinges between neighboring bands, which have constant directions. Those hinges nest on their respective transverse pages. In three rows distinct transverse seams use distinct pages.

The [recognizer](longitudinal_code.py) uses this direct witness for a whole-grid run and otherwise applies the [kernel scan](run_kernel.py) and [packet lift](monotone_packets.py). Run the following from this folder.

~~~sh
python3 run_kernel.py --check --solver /path/to/cadical
python3 longitudinal_code.py --census
~~~

The checks cover all eight row-direction vectors and four initial transverse orientations at two width parities, both in isolation and with an outside column. The optional solver compares complete total-order models of original and reduced inputs, including examples from the interleaved-outer-row and successive-packet cases. In the 20 solver comparisons, 16 instances folded and four were infeasible. The [Lean file](lean/MonotonePackets.lean) verifies the consecutive-gap obstruction, the inequality excluding overlapping inner columns, and the synchronized-window counting bounds given the stated rank conditions. The rank decomposition, the row-wise transverse rematching and the general packet lift above are written proofs. The parameter counts columns outside **one** interval. There is no logarithmic bound on that count for all prescribed MV inputs.
