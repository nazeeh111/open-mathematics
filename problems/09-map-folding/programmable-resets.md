# Independently selected resets in a three-row map

Let $D=\{0,1\}^3\setminus\{111\}$. For every even $k\ge2$ and every subset $S\subseteq\{1,3,\ldots,k-1\}$, there is a fully MV-labeled $3\times(26k+4)$ grid with $k$ designated triples of comparisons in each half. Its relation on the two readouts is exactly the graph of a function $F_S:D^k\to D^k$. For a word $(x,y,z)$ in frame $i$, the output word is $(x,y,0)$ if $i\in S$ and $(x,y,z)$ otherwise. All $7^k$ input vectors have simultaneous folding witnesses. The choice of $S$ is encoded entirely by crease labels.

Use the [capped mirrored bank](mirror-register.md), with the two-column exterior cap on each arm. Number the frames from one in the order from the exterior cap to the center. Use center phase 1, so the three arrows across the center from left to right have signs $(+,-,+)$. For each selected frame, reverse the three labels incident to its right-arm top-row cell at the physical mirror of the third readout. This cell is at slice 8 within that frame, counting from zero. The changes are disjoint. Logical readout conventions on the ordinary rank-reversed even frames are the same as in the base bank. [Label generator](arbitrary_reset_sound.py)

## Necessity

Restricting a fold to the unchanged left frames puts its input in $D^k$. At a selected right-hand column the transverse directions give $C<B<A$, forcing $[A<C]=0$. At every other readout we must prove agreement. Use the original [sixteen-slice window and Boolean invariant](mirror-register.md#why-a-mismatched-pair-cannot-fold), updating its mismatch flag only on comparisons required to agree.

Process two frames at a time. In an altered pair, the three reversed hinges have endpoints at offsets 7 through 9. Every window constraint affected by a reversed hinge has latest endpoint at most $9+15=24$ in that pair. No later pair or center-seam test can use one of those hinges. The fifteen-slice history at the next boundary starts at offset 11, so all clauses restricted entirely to it remain unchanged. Each pair therefore has just two possible live transitions, regardless of the program on preceding or subsequent pairs. The inputs to the invariant at successive boundaries are identified by translation through 26 slices, preserving page parity.

For an ordinary pair, initialization and invariant preservation are proved by the original obligations. For an altered pair, the verifier generates the altered live constraints and omits exactly the selected comparison from the flag update. It proves initialization (992,680 clauses) and preservation (1,745,047 clauses) with the same invariant. One further obligation for phase 1 excludes a true final flag after any choice of pairs (322,272 clauses). Induction over the actual sequence of choices now forces all required equalities. Each exclusion was replayed with Lean's proved LRAT checker. [Generator and obligations](arbitrary_reset_sound.py)

## Sufficiency

Group each consecutive pair of frames on the left arm with its two physical mirror frames on the right arm. The outermost group also contains both two-column caps. Give each group its own contiguous block of ranks, ordered by increasing distance from the exterior caps. Within each block, temporarily omit edges to neighboring blocks and the final central seam. All interblock edges lie on longitudinal page 1 and point from the earlier block into the later one.

Write $L$ and $R$ for the left and right arm at a boundary, and read from bottom to top. Each interior block has incoming ports in the order $A_R,A_L,C_R,C_L,B_L,B_R$ and outgoing ports in the order $B_R,B_L,C_L,C_R,A_L,A_R$. Every incoming port precedes every outgoing port. The first block needs only the outgoing list. On page 1, no private hinge interval contains any such port strictly between its endpoints. These properties, the exact input and output words, the hinge directions, and private noncrossing can be checked on one block at a time. There are 49 input pairs for each of the four cases (first or interior, altered or ordinary). The ordinary blocks use checkerboard twins of existing witnesses. The altered blocks use [explicit rank lists](reset_blocks.json). The [verifier](reset_register.py) checks all 196 cases against the actual directed grid. The fixed widths of these blocks make this a finite construction for arbitrary $k$.

Concatenate the chosen orders. At each block boundary the six matching end ports occur in reverse order, so the six joining intervals nest. A private interval crossing a join would strictly contain its incident port, contrary to exposure. Joins at consecutive boundaries are disjoint because incoming ports precede outgoing ports throughout their common block. More distant boundaries use disjoint rank ranges. At the center the three seam edges join successive pairs in the last outgoing list with precisely the phase-1 directions. Exposure prevents a crossing with a private interval, and incoming ports there precede all seam endpoints. The resulting full order realizes the prescribed pair $(s,F_S(s))$ for any $s\in D^k$.

The [Lean splice theorem](lean/ResetSplice.lean) proves that any finite sequence of rank blocks with these interface properties has forward-pointing, nonalternating edges. It also checks the argument for the three terminal seam edges. The finite tables and physical edge decomposition are connected to its hypotheses by the checks and argument above. The all-length translation of crease labels into the SAT obligations remains a written proof.

## Reproduction and scope

Run from the problem folder. The solver and independent checker paths in the last command can be obtained by the [LRAT build instructions](mirror-register.md#reproduction-and-verification-scope).

~~~sh
python3 reset_register.py --check
python3 reset_register.py 101 010 011 000 --reset 1 3
python3 arbitrary_reset_sound.py --solver /path/to/cadical --lrat-checker /path/to/check-guard-lrat
~~~

The example prints the complete assignment of crease labels, the right readouts and a folding order. The default soundness replay includes the original five obligations and the three added here. [A separate 30-column verification](asymmetric-capped.md) kernel-checks explicit witnesses for a single reset and for a second modification that preserves exactly the six diagonal words from 000 through 101.

The construction can erase a selected bit while preserving unboundedly many other choices. Every output coordinate still depends only on its corresponding input coordinate. The [conditional hardness reduction](column-logic.md) needs a variable matching between different coordinates. The later [NP-completeness proof](grid-hardness.pdf) uses a common permutation of passes to implement comparisons directly.
