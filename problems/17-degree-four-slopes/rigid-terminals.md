# A flexible quartic frame with arbitrarily many rigid terminals

A degree-four frame that is rigid under fixed edge directions has at most six unused edge incidences. For the matching lower-bound strategy it would suffice to constrain the *terminals* carrying the new edges. The following construction separates these two requirements. It gives a flexible frame with linearly many unused incidences at terminals whose entire placement is fixed up to translation and common scale.

All edges of the frame carry prescribed directions from one fixed finite palette. Some matchings added to the remaining terminals then require arbitrarily many distinct directions. **The prescription is essential:** the argument does not give an unbounded ordinary slope number. In fact the example using a reversing matching below has bounded bandwidth.

## One block

Take the four points U₀,…,U₃ and two vectors a,D given by

    U = [(5,−4), (−5,−1), (−2,−2), (−3,−4)]
    a = (5,6),   D = (50,7).

Write Vᵢ=2Uᵢ and Tᵢ=Uᵢ+a. Make a diamond (a complete graph on four vertices minus edge 01) on the U points and another diamond on the V points. Add U₀V₀ and U₁V₁. Join each Tᵢ to Uᵢ and Vᵢ. This gives twelve vertices and twenty edges. All eight diamond vertices have degree four and each Tᵢ has degree two. Use the directions in these coordinates as the edge labels.

Every realization of a triangle with its three noncollinear edge directions fixed is a translate and scalar multiple of the original triangle: determine it from a single edge, then intersect the other two lines. The two triangles in each diamond share an edge. Consequently a legal redrawing of the diamonds has points t+sUᵢ and t′+2rUᵢ for some translations and nonzero scalars. The two spokes force t′−t parallel to both U₀ and U₁. They are nonparallel, so t=t′.

The lines for the two edges at Tᵢ now intersect uniquely at
$$
 t+sU_i+(2r-s)a .
$$
Indeed their directions are a and a−Uᵢ respectively, which are nonparallel in the listed coordinates. Thus **the four T points move by one common homothety and translation**. The block nevertheless has an internal motion even when they are held fixed: take s=1, vary r near 1, and translate to cancel the common terminal displacement. Finite positive clearances preserve validity for a sufficiently small change.

## Locking the terminals along a chain

Use N copies of the block at offsets hD for h=0,…,N−1. Join T₀,T₁,T₂ of each copy to T₁,T₂,T₃ respectively of the next. These three directions are also fixed once for the whole family. The width of a block's x interval is less than 50, so the x interval of a joining segment meets only the two adjacent block slabs. Checking one and two blocks verifies properness for every length. There are 12N vertices and 23N−3 edges, leaving 2N+6 unused incidences. In an interior block the terminal degrees are 3,4,4,3.

Fix a redrawing of the first block's terminals, and normalize their common translation and scale to the reference placement. Suppose the previous block's terminals are fixed. A deviation at the next block has the form u+vTⱼ at terminal j, with one vector u and one scalar v. The required direction w=D+Tⱼ−Tᵢ of each joining edge gives det(u+vTⱼ,w)=0. The coefficient rows on (uₓ,uᵧ,v) are

    (10,−40,−200), (6,−53,−194), (5,−49,−88).

Their determinant is −24,940. Thus the next terminals also remain fixed. Induction proves simultaneous terminal rigidity for every legal realization of the labeled directions, including drawings far from the reference positions. Internal flexes remain in the separate blocks. This is why applying a rigid-frame edge count to the entire chain would be invalid.

## A matching with unboundedly many required directions under the labels

Put P=T₀ and Q=T₃, so Q−P=(−8,0) and |det(D,Q−P)|=56. For any positive integer m take 56(m−1)+1 blocks. For i=0,…,m−1 add the edge from P in block 56i to Q in block 56(m−1−i). These edges form a matching using spare terminals. Their vectors are Q−P+56(m−1−2i)D. No two are parallel, since D is not parallel to Q−P. All labeled redrawings preserve these m different directions up to simultaneous scaling.

The reference coordinates really do extend to a legal drawing. For a potential third point W+kD, where W is a local block point, the determinant with a matching segment from P+hD to Q+jD is congruent modulo 56 to det(Q−P,W−P): j−h is a multiple of 56 and det(Q−P,D) is also a multiple of 56. For the ten local points other than P,Q the residues are nonzero. For W=P or Q, intersection with the line is possible only in the respective endpoint block, since D and Q−P are independent. This also works if the reversal is replaced by any permutation of the selected block indices; the number of directions then equals the number of distinct signed index differences.

These augmented graphs belong to the [matching-extension class](matching-reduction.md). Number each block U₀,…,U₃,V₀,…,V₃,T₀,…,T₃ by 0,…,11. In every block use the internal matching (0,2),(1,3),(4,7),(5,9),(6,10), together with the newly added matching on selected T₀ and T₃ vertices. This covers every degree-four vertex. The edge directions prescribed for the obstruction include edges of that internal matching.

For the reversal, list the blocks from the two ends towards the middle, alternating ends. Consecutive original blocks are at distance at most two in this order, and a block and its reversal are at distance at most one. Keeping the twelve vertices of each block consecutive gives bandwidth at most 35. Partitioning the resulting vertex order into intervals of 35 gives a path-partition of width 35. The [tree-partition construction](tree-partitions.md) thus supplies a fixed finite palette when directions may be reassigned. An unboundedness proof for entry 17 would have to control such reassignments or find another family.

Run `python3 port_chain.py` to check the geometry, determinant, terminal degrees, ranks of the finite controls and the matching arithmetic using integers and rational elimination. These computations verify the examples. The block and induction arguments cover arbitrary N and m.

The [permutation redraw](permutation-redraw.md) gives a common 14-direction palette for every spaced permutation when labels are free. The [subcubic terminal bound](subcubic-terminals.md) explains the need for higher-degree interior vertices to lock more than six unused incidences.
