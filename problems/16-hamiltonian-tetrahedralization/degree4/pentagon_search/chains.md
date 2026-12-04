# Simultaneous degree-five insertion can force one exterior change per vertex

For every positive integer $k$, there is a convex simplicial 3-polytope in general position with $k$ distinct degree-five vertices to insert. Before insertion a cone at one vertex $q$ has a spanning cell path. No inserted vertex is a neighbor of $q$. Designate the five exterior cells of each of the $k$ copies as in the [single-insertion example](frozen.py). Every Hamiltonian vertex tetrahedralization after insertion omits at least $k$ of these $5k$ cells. The enlarged hull has $8k+2$ vertices. The minimum number of ordinary geometric flips to reach any Hamiltonian mesh is exactly $k$ from each of two starting meshes: the old cone extended by the visible cap tetrahedra, and the new cone at $q$. The first starting mesh attains the omission bound in $k$ reverse flips, and the second attains the distance bound in $k$ forward flips.

## The local paths and flips

Use the coordinates and labels of the [exact ten-point fixture](frozen.py). Its two marked triangles are $2hq$ and $qtw$. Each is a strict true facet both before and after insertion of $x$. The following path spans the old $q$-cone, starting and ending at the owners of the marked triangles.

```text
12hq  012q  023q  234q  034q  04qt  01qt  1qtw
```

To insert $x$, first add the three cells $012x,023x,034x$. In that mesh the three cells $023q,034q,234q$ form the ring around edge $3q$. Replace them by $0234,024q$. This geometric reverse flip is valid: the segment $3q$ crosses the relative interior of $024$, so the five vertices bound a convex triangular bipyramid. In the orders $0,2,4$ and $3,q$, the intersection has positive barycentric weights proportional to $(3878,13765,3630)$ and $(1964,1075)$. The following path spans the new mesh with exactly the same terminal owners.

```text
12hq  012q  012x  023x  034x  0234  024q  04qt  01qt  1qtw
```

Of the five designated cells $12hq,234q,01qt,04qt,1qtw$, only $234q$ has disappeared. Conversely the exact local result proves that no Hamiltonian mesh of this ten-point convex copy can retain all five, even with free endpoints. Both the geometric cell compatibility tests and the face-adjacency graphs are preserved in any realization with the same signs of the four-point determinants as the fixture.

There is also a one-flip repair starting from the cone at $q$ in the enlarged hull. Its upper star around $qx$ has the five cells over the sides of the pentagon. Together with the five designated cells these form the full cone. Replace $01qt,04qt$ by $014q,014t,14qt$, using the strict crossing of segment $14$ with the relative interior of $0qt$. Its barycentric weights in the orders $0,q,t$ and $1,4$ are proportional to $(37,105,170)$ and $(389,235)$. A path from the same left owner to the same right owner is

```text
12hq  12qx  23qx  234q  34qx  04qx  01qx  014q  014t  14qt  1qtw
```

## The geometric chain

Take $k$ copies in a row with one tetrahedron between each consecutive pair. Glue the right marked triangle $qtw$ of one copy to a face of the spacer, and its next neighbor's left triangle $2hq$ to another spacer face. Identify $q$ with one endpoint of the edge common to the two spacer faces throughout. Both faces of a copy meet only at $q$. Adjacent copies consequently share exactly two vertices and nonconsecutive copies share only $q$. The total number of vertices is $10k+4(k-1)-6(k-1)=8k+2$. Both before and after deleting every $x$, the hull is the union of the corresponding convex copies and spacers. Its facets are the original facets except the canceled pairs at gluings.

One can arrange these connected sums simultaneously in the two hulls. At each attachment the old and enlarged incoming copy have the same strict base facet. Place the incoming copy in the opposite halfspace, with that triangle fixed. In affine coordinates in which its base plane is $z=0$, the origin is in the relative interior of the base, and the incoming copy has $z≥0$, apply

$$ (y,z) \longmapsto \left( y/(1+Lz),\;\epsilon z/(1+Lz) \right). $$

Here $y$ is the two-dimensional coordinate along the base. For large $L$ every nonbase incoming vertex projects strictly inside the base triangle. Positive sufficiently small $ε$ then places each incoming vertex strictly inside every nonbase supporting halfspace of both host hulls. Conversely all nonbase host vertices lie strictly inside the incoming nonbase facet halfspaces for small $ε$. Indeed the incoming upper surface over the base is the graph of a positive concave piecewise affine function on the base interior: since all other vertices project strictly inside, each nonbase facet has a plane of finite slope and its inner halfspace is below that plane. Vertical scaling makes each of these planes tend to $z=0$, while every nonbase host vertex has strictly negative height. The hosts and incoming copies meet exactly in the chosen triangle, and the remaining facets bound their convex union. Repeat at the next strict marked facet. Finite strict inequalities ensure that small generic perturbations of all distinct labeled points preserve both hulls, all patch orientation signs and all paths, and avoid every global four-point coplanarity. Rational parameters and rational generic perturbations suffice.

Each seam plane cuts the whole enlarged hull in precisely its marked triangle, even after subsequent gluings. All three sides of that triangle remain true edges. A supporting plane through any side restricts in the seam plane to its side line, since the seam has material on both sides. The three supporting halfspaces cut out exactly the triangle within that plane. Each copy is the portion of the whole hull between its two seams, or beyond its only seam in an end copy. The same reasoning applies to the smaller hull. Since all gluing triangles contain $q$, concatenating the old paths with one spacer tetrahedron between successive paths gives the ordinary cone over the facets missing $q$ in the smaller hull.

## Why a Hamiltonian mesh must alter every copy

Suppose a final tetrahedralization retains all five designated cells of some copy. Its terminal cells $12hq$ and $1qtw$ are among those five. Every seam of that copy therefore occurs as an entire face of a retained tetrahedron. No other tetrahedron can straddle its plane: such a tetrahedron would meet the relative interior of the full triangular section in its own interior, violating conformity. Thus restricting the final mesh to this copy gives a tetrahedralization using exactly its own vertices. Across each seam there is exactly one dual edge, since precisely one tetrahedron on each side owns the triangle. Deleting that edge separates the two sides of its cut.

A spanning path visits an internal copy in one contiguous interval. Indeed its only connections to the two nonempty exterior parts are those two distinct single-edge cuts. It must traverse each once, and cannot leave and return. In an end copy a spanning path likewise has one contiguous interval, because there is a single seam and a single crossing. With $k=1$ the whole path already lies in the copy. In every case restriction would give a spanning path on a local mesh retaining all five cells, contradicting the single-copy obstruction. This argument obtains seam preservation from the two retained terminal tetrahedra in the particular copy under consideration; it imposes no seam condition on a competing global mesh.

The designated cells of distinct copies are distinct, so at least $k$ must be omitted. For attainment, perform the displayed reverse flip independently in each copy. Its support stays inside that copy and all gluing faces survive. Concatenate the displayed placing-repair paths through the spacer tetrahedra to obtain a Hamiltonian mesh omitting exactly $k$ designated cells.

## Exact flip distances

Both starting meshes contain all five designated cells of every copy. In any sequence ending at a Hamiltonian mesh, mark the first move removing a designated cell from each copy. In a strict $2↔3$ flip, any pair of removed tetrahedra share a triangular face: the pair on the two-cell side meet across their common triangle, and the triple on the three-cell side forms a three-cell ring. Original designated cells from distinct copies share at most two vertices. Their first removals must therefore be different moves, even if earlier moves crossed a seam or deleted a spacer. This proves the lower bound of $k$ for both starting meshes. The displayed reverse flip in each copy attains that bound for the placing extension. The forward flip in each copy, with its displayed terminal-to-terminal path and the same spacer traversal, attains the bound for the enlarged $q$-cone.

Nazeeh Abdul-Hadi selected the universal vertex-only problem and required all-mesh exclusion for any proposed counterexample. OpenAI Codex developed the chain construction and its exact count of exterior omissions. The constructed polytopes themselves have Hamiltonian meshes. The chain gluing, its exact-distance argument and the passage from geometry to local arithmetic constraints are written proofs.

## A family of intermediate meshes

Fix either starting mesh on the enlarged hull. For a subset A of the copies, apply its displayed repair in exactly those copies. Between two such meshes indexed by A and B the ordinary flip distance is exactly the size of their symmetric difference. Independent flips attain it. For each copy where the states differ choose an original tetrahedron present at the start of this comparison and absent at the end. Two chosen cells from different copies cannot share a triangular face, so their removals require separate flips. This also shows that the minimum distance from the mesh indexed by A to *any* Hamiltonian mesh is exactly k minus the size of A. Each unrepaired copy still retains its five designated cells, and repairing those copies attains the bound.

Run `python3 degree4/pentagon_search/chains.py 3` in the problem folder. The [rational constructor](chains.py) accepts any positive number of copies. Pass `--json` for integer homogeneous coordinates. It tests strict supporting planes at each attachment and preserves all nonzero orientation signs during a final rational perturbation. The two starting hulls, all local determinant signs and the three terminal-to-terminal global paths are checked. The [single-copy verifier](frozen.py) independently checks cell intersections and volume.

Run `lean FrozenInsertion.lean` from the Lean folder with Lean 4.19.0. The [single-copy Lean certificate](../../lean/FrozenInsertion.lean) checks seventeen affine intersection certificates, the nineteen remaining possible extra cells, and the eight completions passing the volume and mod-two boundary tests. None of their full dual graphs admits a spanning path with free endpoints. The positive trace theorem checks the marked ten-cell sequence and its one omitted designated cell. The Python verifier separately checks geometric conformity of the positive mesh.
