# One cyclic triple and one transitive triple

Let A be a directed triangle and let B be a transitive triple. Every exterior vertex has uniform incidence to A and uniform incidence to B. Of the 512 labeled ways to orient edges between A and B, **506 guarantee a decreasing reversal within the six vertices for every exterior**. The remaining six are cyclic relabelings of masks 84 and 245. These are open cases of the boundary argument.

Use cyclic labels 0,1,2 on A and forward labels 3,4,5 on B. Bit 3i+j records i → 3+j. For 476 masks an edge within a triple lies on a triangle and has no two-edge shortcut in the core. Uniform incidence prevents any exterior shortcut. The [shortcut injection](structure.md) gives strict descent.

The other 36 masks have twelve representatives under rotations of A. For ten representatives the [checker](triangle-chain.py) finds a list of edges whose individual reversal changes have strictly negative sum. Each occurrence is a separate comparison with the original graph, so repeated edges give integer weights. The internal cycle changes sum to a negative number. For every multiset of internal path endpoint colors, the weighted sum of tuple-count changes is nonpositive. The [ordered-gap counting proof](triangle-pair.md) then gives a negative sum of total changes for arbitrary exterior. The [transcript](triangle-chain.txt) specifies each witness list. Reproduce it with `python3 triangle-chain.py | diff - triangle-chain.txt`.

## Exact remaining comparison

Define an exterior path of type IJ to be a nonempty simple path entirely outside the core whose first vertex is beaten by triple I and whose last vertex beats triple J. Let N(IJ) count such paths and N(IJ,KL) count ordered vertex-disjoint pairs with the prescribed types. All lengths, including singleton paths, are allowed. For mask 84, the change from reversing 3 → 4 is exactly

$$
-1-N(BA)-3N(AB)+4\big(N(AA,BB)-N(AB,BA)\big).
$$

For mask 245 exchange the coefficients 1 and 3 on the single-path counts. In particular, both cases have descent whenever N(AA,BB) ≤ N(AB,BA).

To derive the formula, the core cycle change is −1. A single internal run of type AB closes along an exterior path of type BA, and conversely. For two internal runs of types AB and BA, root at the start of the unique AB run. The two exterior connectors have types BB and AA. For internal runs AA and BB the connectors have types AB and BA. Each multiset coefficient must be divided by two for these two differently typed runs, yielding +4 and −4. All other coefficients vanish. The checker verifies the complete coefficient dictionary in each residual representative.

## Every transitive exterior

For either residual mask, a transitive exterior always supplies a decreasing reversal in the full tournament, possibly within the core. Consequently this holds for all 512 masks. Write the exterior in forward order and label each position by the subset of {A,B} that beats it. If the label at a position strictly contains the next label, the forward arc between them has no two-edge shortcut: no exterior vertex lies between them and no core vertex can provide one. Any core vertex from a triple in the set difference gives a triangle on the arc. The shortcut injection gives strict descent.

Otherwise empty labels form a prefix and full labels a suffix. Prefix vertices precede the rest of the tournament and suffix vertices follow it, so they can be removed for a core reversal. The remaining word has only the two singleton labels, written A and B. A path now has type IJ precisely when its first letter is I and its last letter is the other letter than J.

**Path inequality.** In every binary word, the number of pairs of disjoint increasing subsequences, one changing A to B and one changing B to A, is at most the number where one starts and ends A and the other starts and ends B. In the preceding notation this says N(AA,BB) ≤ N(AB,BA).

Fix the union of the two subsequences and retain only its positions. Name the paths by their different starting letters. Count changing pairs positively and unchanged pairs negatively. If there is a cut between successive positions with both paths using positions on both sides, exchange the suffixes of the two paths after the earliest such cut. The paths remain increasing, keep their starts, and exchange their ends. The cut is just after the later starting position: both paths have a later position whenever any such cut exists. It remains the earliest cut after the exchange. Thus these terms cancel in pairs.

For a surviving positive pair both paths have at least two positions. Their index intervals must be disjoint: if they overlapped, the cut just after the later start would split both. They therefore partition the word into two consecutive blocks. The two end letters of the whole word agree, and the letters immediately on both sides of the block boundary equal the opposite letter. Make the last position of the first block a singleton path, and put every other position into the other path. This gives a surviving negative pair with the same union. The singleton is interior, and the other path has at least three positions. Its index determines the original block boundary uniquely. This injection proves the inequality. Substitution in the exact formula gives a strictly negative core change in both masks.

**Why an exterior reversal is sometimes needed for this argument.** Encode labels by 0 (empty), 1 (A), 2 (B), 3 (both). In mask 84 use the word consisting of 2, then k zeros, k threes, and a final 2. Set s equal to two to the power k. There is no AB path. BA paths from first to last have s² choices, and those using exactly one of these endpoints have 2s choices in total. Other BA paths are impossible. An AA path starts in the block of threes and ends at the last position. A BB path starts at the first position and ends in the zeros. The choices are disjoint and independent, giving (s−1)² pairs. Thus reversing 3 → 4 changes the count by 3s²−10s+3, positive for every k≥2. At k=2 direct least-vertex enumeration gives 3,562 cycles before reversal and 3,573 after. Fifteen other edge choices give a strict decrease. This example disproves a universal sign assertion for that selected arc.

Run `python3 chain-linkage.py | diff - chain-linkage.txt`. The [control](chain-linkage.py) processes positions in order, leaving each unused or appending it to one of the two paths. It separately recounts every edge reversal of the twelve-vertex example and checks the binary inequality through word length ten. [Transcript](chain-linkage.txt)

## Ordered monochrome blocks with arbitrary internal tournaments

The binary path inequality also holds if each position in the word is replaced by an arbitrary nonempty tournament of its color, with all edges between blocks pointing forward. In particular, for a binary-labeled exterior it suffices that every strongly connected component is monochrome. The selected core reversal then strictly decreases the total for either residual mask. Whole exterior source blocks beating both triples and whole exterior sink blocks losing to both may also be prepended and appended: a path connecting core vertices cannot visit them.

Here is an injection that preserves the exact set of used vertices, even inside nontransitive blocks. Fix that set. As before, count pairs with both paths changing color positively and pairs with both preserving color negatively, requiring distinct starting colors and distinct ending colors. A cut now lies between blocks. Whenever both paths straddle a cut, swap suffixes after the earliest such cut. Each new join crosses a forward block boundary, so both new sequences are directed paths. Their initial portions stay fixed and both have a nonempty suffix, so the cut immediately after the later starting block is still the earliest. This is a sign-reversing involution.

For a remaining positive pair, each path visits at least two blocks. Their starting blocks differ because the start colors differ. Name the paths P,Q in increasing order of starting block. The last block j visited by P is at or before the starting block of Q, since otherwise both straddle the cut immediately after Q starts. Detach the entire final segment S of P within block j. Keep S as one path and concatenate the nonempty remainder of P with Q. The new join crosses strictly forward. The concatenated path has equal start and end colors, opposite to the color of S. This is an unpaired negative term since S cannot straddle a block cut.

Only S lies entirely in one block: the other path starts before j and ends strictly after j. The first vertex of the concatenated path in block j or later recovers the start of Q. Cutting there and reattaching S to the initial portion recovers P. This inverse also works when Q starts in block j and uses other vertices there. Thus the surplus negative terms cover all surviving positive pairs.

The [separate control](binary-linkage.py) lists simple paths in an arbitrary colored tournament by their exact vertex sets and endpoint colors. A subset sum counts the possible second paths on the complement. It checks every internal orientation and every block coloring for three ordered blocks of sizes 3,2,3. Run `python3 binary-linkage.py | diff - binary-linkage.txt`. [Transcript](binary-linkage.txt)

The [signed path-cover theorem](colored-linkage.md) extends the binary conclusion to all tournaments, including strongly connected components with both colors.

[Common sources and sinks](neutral-linkage.md) can also be included under the stated block and ordering conditions.
