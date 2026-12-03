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
