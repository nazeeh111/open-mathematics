# A matching extension that works on the original graph

Suppose deleting a matching from a graph of maximum degree four leaves components of at most four vertices. **One fixed set of at most 14 directions suffices for every such graph**, with no restrictions on which components the matching joins. In particular the quotient recording those joins can have unbounded treewidth. This proves a special case of the [matching reduction](matching-reduction.md). The unrestricted cubic remainder may have arbitrarily large connected components.

## Eight directions for a four-edge-connected quotient

Let Q be a loopless 4-edge-connected 4-regular multigraph. Make a graph E(Q) by replacing every vertex with a complete graph on four vertices, assigning one distinct vertex of this clique to each incident edge. Join the two assigned vertices for every edge of Q. These last edges form a perfect matching. We give E(Q) one universal palette with at most eight slopes. Parallel edges of Q use different ports in both cliques.

Decompose Q into a red and a blue cycle factor and orient every cycle cyclically. Each vertex has one incoming and one outgoing edge of each color, including in a two-edge cycle. For existence, orient an Euler tour and split its 2-regular bipartite out-copy/in-copy graph into two perfect matchings. The resulting directed factors give the required cycles.

Choose a rational circulation t on the oriented quotient with tₑ distinct for all edges. Indeed, for any two edges e,f, deleting f leaves e on an undirected cycle: otherwise e,f contain an edge cut. A signed circulation around such a cycle takes value ±1 on e and zero on f. Thus each equality tₑ=t_f cuts out a proper subspace of the rational circulation space. Finitely many proper linear subspaces cannot cover a vector space over an infinite field. Equivalently, use a fundamental-cycle basis and take an integer combination with sufficiently separated powers as coefficients.

For the four ports at vertex v write R−,R+,B−,B+ for red incoming, red outgoing, blue incoming, blue outgoing. Conservation gives
$$
 \lambda_v=t_{R+}-t_{R-}=t_{B-}-t_{B+}\ne0 .
$$
Use the origin $C_v=(t_{B-},t_{R-})$ defined by the two incoming edges. Use a single template with four points in the displayed port order:
$$
 (a,0),\quad (b,1),\quad (0,c),\quad (-1,d).
$$
Place each template point q at Cᵥ+λᵥq. On a red edge e both assigned ports have y=tₑ; on a blue edge both have x=tₑ. All matching edges therefore have two possible directions. The internal clique edges use the six directions of the common template.

## Why every segment is clear

Choose the template parameters generically for now. Each port varies along its assigned horizontal or vertical line with nonzero speed in exactly one of the four independent parameters.

- The template has distinct points, no collinear triple and no horizontal or vertical internal chord. Each forbidden equality is a nonidentically zero polynomial: points on different prescribed lines can be moved independently, and the two horizontal lines and the two vertical lines within a bag are distinct.
- Different ports of the same role in different bags have different assigned line offsets, since the incoming edges at two vertices (or the outgoing edges at two vertices) are distinct. Different roles have independent parameters and can avoid coincidence. In particular the two endpoints of every matching edge are distinct.
- On a horizontal matching line the only red points are the two ports of its edge, since the red-edge offsets are distinct. A blue point avoids that height by its freely varying vertical coordinate. The vertical case uses the same argument with coordinates exchanged.
- Consider an internal line through ports of roles i,j at v and a foreign point at w. If its role is neither i nor j, varying its parameter moves it along an axis which is not parallel to this internal chord. If its role is i, it is distinct from the ith point at v by the offset observation. Fix their common parameter so the ith point at v is off the line on which the jth point at v moves. This is possible because the two prescribed lines are distinct. Varying the jth point now avoids the line determined by the two ith points. Interchanging i,j covers the final case.

These exclusions are finite for each input. They are all nonzero rational polynomials of total degree at most two (use a nonzero coordinate difference for each distinctness test). Thus a *single explicit* template works for every quotient: take α to be the positive real root of X⁸¹−2 and take (a,b,c,d)=(α,α³,α⁹,α²⁷). Exponents of distinct monomials of total degree at most two have distinct base-three encodings and are at most 54. Eisenstein at two gives α degree 81, so none of these nonzero polynomials vanishes. The common palette consists of the coordinate axes and the template chord directions. Every edge line is free of third vertices.

## Arbitrary quotients and components of size at most four

For any connected loopless quartic multigraph Q, E(Q) is simple and remains connected upon deleting a vertex. Such a deletion removes only one matching edge; each clique remains connected and Q has no bridge. A two-edge cut of E(Q) cannot separate vertices within a single clique, because a cut of K₄ has at least three edges. Consequently its atoms under two-edge cuts are exactly the unions of cliques over corresponding atoms of Q: a cut respecting the cliques has the same size in Q. The [assembly argument](matching-reduction.md) applies directly to E(Q), with no path subdivisions or articulation rotations. Each clique port has only one external incidence. Thus the virtual attachment pairs at each expanded atom are themselves a matching, and a single socket color suffices in each of the two parameter sets. This requires just four socket directions and two alternating path directions.

For a nonsingleton atom of Q, its completed quartic torso is 4-edge-connected, including when parallel edges occur. The cut-lifting proof still holds even when Q itself has an articulation. A virtual loop at a vertex of a nonsingleton torso would leave at most two incidences in the singleton cut at that vertex, which is impossible. The actual simple internal graph of the corresponding atom of E(Q) is a subgraph of the clique expansion of this loopless torso: each virtual edge simply pairs two of the currently unused ports. For a singleton atom of Q the actual internal graph is K₄. Every atom thus has an eight-direction drawing in the palette above. This proves the count 8+6=14.

The six auxiliary directions can also be fixed for this class, should a single palette be desired. There are only countably many finite quotient graphs up to labeling. Fix the rational circulations and initial algebraic template placements for each. The exclusions for the two direction sets and the temporary paths are proper polynomial equalities over the field generated by those coordinates, as proved in the assembly argument. This field is countable. Choosing the six parameters algebraically independent over it meets every exclusion for the countable collection. The individual positive scales remain free at every finite insertion.

Finally put each component of the graph remaining after matching deletion in a separate four-vertex clique, padding it with dummy vertices if necessary. A matching edge within a clique is already present. Every vertex used by a matching edge between two distinct cliques uses just one external port. Make two copies of the padded graph and join each still unused port to its counterpart in the other copy. The quotient on the cliques is now a loopless 4-regular multigraph, possibly disconnected, and the expansion contains the desired graph as a subgraph. Translation separates disconnected components without changing the fixed palette.

## Replay and verification

Run `python3 clique_matching.py`. It uses exact integer circulations and checks vertex separation and every supporting line. The K₅ and K₄,₄ quotients, the doubled four-cycle, and the four-parallel-edge quotient all give eight slopes in the reported coordinates. The finite replay uses a rational template for these controls; the algebraic argument above makes the template independent of the input. [Lean verification scope](lean/README.md)
