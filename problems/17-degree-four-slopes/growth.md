# A reduction by metric growth and treewidth

Fix any integers T and R at least two. **Entry 17 has a positive answer if and only if it has a positive answer for disjoint unions of 4-regular components satisfying both of the following conditions.**

- Each component has treewidth greater than T.
- In each component there is a vertex v and an integer r ≥ 2 for which the radius-r graph-distance ball has more than rᴿ vertices.

The vertices and radii may be different in different components. This reduction applies separately for every fixed pair T,R. In particular a proposed unbounded family cannot work merely by putting high-treewidth, slow-growing components next to fast-growing components of bounded treewidth. The proof requires a common palette across all the discarded components.

## Polynomial growth and edge displacements

For any class of finite simple graphs the following three conditions are equivalent.

1. Some finite ρ bounds all ball sizes by |B(v,r)| ≤ r^ρ for every integer r ≥ 2.
2. Some integer m suffices to draw each graph properly in the plane with at most m distinct edge displacement vectors up to sign. Both length and direction count, and the vectors may depend on the graph.
3. One finite set of real algebraic planar vectors supplies all the edge displacements up to sign in proper drawings of every member.

**Proof.** Given a drawing as in condition 2, a walk of at most r steps has displacement equal to an integer combination of the m vectors with coefficients between −r and r. Distinct vertices have distinct positions. Thus a ball contains at most (2r+1)ᵐ ≤ r³ᵐ vertices for r ≥ 2. Also condition 3 implies condition 2 directly.

For the remaining implication use the theorem of Krauthgamer and Lee. Bounded ρ gives a fixed integer d ≥ 1 such that each connected graph in question embeds as a subgraph of the integer lattice in d dimensions with edges joining points at maximum-coordinate distance one. Apply the theorem to individual components and translate the finitely many integer images into separate boxes. Every edge vector is a nonzero member of {−1,0,1}ᵈ. On a coordinate where its displacement has magnitude one, an interior point lies strictly between consecutive integers. Hence no such edge contains a third lattice point. [Krauthgamer and Lee, *The intrinsic dimensionality of graphs*](https://doi.org/10.1007/s00493-007-2183-y)

A single projection works for the entire lattice. Let α be the positive real root of X^(d²)−2, irreducible by Eisenstein at 2. Send the ith standard basis vector, indexed from zero, to

$$
 (\alpha^i,\alpha^{di}) .
$$

The first projected coordinate is injective on rational vectors by the algebraic degree of α. For two independent rational vectors u,v the determinant polynomial of their projections has coefficient uᵢvⱼ−vᵢuⱼ at exponent i+dj. All these exponents are distinct and less than d². Some coefficient is nonzero, so evaluation at α preserves independence. A third point off an edge line therefore stays off it. A third point on the line outside an edge stays outside by linearity and injectivity on the line. This proves condition 3 with at most (3ᵈ−1)/2 vectors up to sign.

The grid embedding in this proof is the result of Krauthgamer and Lee. The algebraic projection is the additional step needed for this drawing model. No historical priority is asserted. A fixed finite set of rational planar displacements would have a common denominator, giving at most quadratically many possible points in a graph ball of radius r. The field of the common projection thus matters for this stronger statement.

## Proof of the reduction

By the [regularization argument](lean/SlopeReduction.lean) it suffices to bound all finite 4-regular graphs. For a given such graph G, keep the components meeting both displayed conditions and call their union H. The discarded components of treewidth at most T have one common palette by the [tree-partition construction](tree-partitions.md). All other discarded components satisfy condition 1 with exponent R; by condition 3 they too have one common palette. Place a drawing of H and drawings of the discarded components in disjoint bounding boxes by translation. Writing M(T), N(R) for the sizes of the two common palettes gives

$$
 \operatorname{sn}(H)\leq\operatorname{sn}(G)
 \leq\operatorname{sn}(H)+M(T)+N(R).
$$

This proves both directions. In a family with unbounded slope number, thresholds T and R can therefore tend to infinity by selecting a subsequence and discarding components anew at each step. The reduced graphs are still allowed to be disconnected. The twelve-vertex example demonstrates why passing to their individual components would require another argument.

There is one direct way to join components. If each has a vertex of degree at most three, attach one such vertex per component to a distinct vertex of a fresh path. The connected supergraph has maximum degree at most four. Any bound on connected inputs therefore transfers unchanged to all mixtures of these deficient components. A saturated 4-regular component uses all four incidences at each vertex and cannot occur as a proper subgraph of a connected degree-four host. Subdivision frees a port, but the two segment directions no longer determine the endpoint direction: their length ratio also enters. More precisely, in any finite valid placement of a replacement gadget with a leaf terminal, sliding that terminal slightly along its incident line preserves its edge direction and all existing strict point–segment separations. If the other terminal is off that line, the direction between terminals varies continuously. This limits recovery by that particular port construction.

The reduction provides neither an absolute slope bound for the retained graphs nor a sequence of them with unbounded slope number.

## Drawings on a bounded number of independent parallel rows

Suppose a proper drawing uses k directions and puts its vertices on L parallel lines, with the endpoints of each edge on different lines. The assignment to lines and the order on each line can both be chosen freely. For connected quartic graphs of girth g≥6, such a drawing must satisfy

$$
 k {L\choose 2} > \lfloor (g-2)/2\rfloor/16 .
$$

Rotate the rows to horizontal lines. For each pair of rows and each nonhorizontal direction there is just one possible displacement vector from the lower row to the upper. Let d denote the number of such vectors actually used, so d≤k times the number of pairs of rows. A vertex at distance r from a fixed root has position given by adding an integer combination of these vectors with coefficient absolute values summing to at most r. The number of possibilities is at most 2ᵈ times the binomial coefficient (r+d choose d), by choosing signs and distributing at most r units among d coordinates. This count also bounds the whole ball.

Take r=⌊(g−2)/2⌋. The radius-r ball is a tree since 2r+1<g, and its last level contains 4·3^(r−1) vertices. If d≤r/16, the count above is at most (34e)^(r/16) < 2ʳ. Indeed (r+d choose d)≤[e(1+r/d)]ᵈ and the function x log(2e(1+r/x)) is increasing for x>0. This contradicts distinctness and proves the inequality.

In particular, on two independent rows the number of slopes grows at least linearly with the girth. The [quartic covers](four-slope-covers.md) have girth growing at least logarithmically with order and admit four slopes with free placement. They can be chosen bipartite by including K₄,₄ among the bases they cover. Each such graph admits proper two-row drawings: put its two parts on separate lines at distinct positions; every open edge segment lies strictly between the rows. Thus the restricted minimum grows at least logarithmically even though the ordinary minimum is exactly four. Allowing more independent rows still requires L of order at least the square root of the girth when k is fixed. The argument uses the prohibition on same-row edges because displacements along a row can have arbitrary length.

### Allowing edges within the rows

There is also a necessary condition when the rows may contain adjacent vertices. Keep k and L fixed and let the quartic girth g tend to infinity. In every such drawing on n vertices, the within-row edges form a spanning union of paths with **o(n) components**, counting isolated vertices as one-vertex paths. More precisely, if c is the number of these components, r=⌊(g−2)/2⌋ and D=k times the number of unordered pairs of rows, then

$$
\frac{c}{n}\le \frac{2\log(2^D {r+D\choose D})}{(r-1)\log 2}.
$$

Indeed each within-row edge joins consecutive points on its line. Thus there are n−c within-row edges. Delete them to obtain H. It has n+c edges and minimum degree at least two, since each original vertex has at most two within-row neighbors. At least c vertices have degree at least three in H: the degree excess above two totals 2c and each vertex contributes at most two. Under the uniform distribution on oriented edges of H, the head has degree at least three with probability at least 2c/(4n)=c/(2n).

Start a nonbacktracking walk with a uniformly random oriented edge and take r−1 more steps, choosing uniformly among the permitted continuations. The oriented edge at every step is again uniform: for a given next edge with tail v, each of its deg(v)−1 possible preceding edges contributes the same probability divided by deg(v)−1. Conditional on the initial oriented edge, the average entropy of the remaining choices is therefore at least (r−1)c log(2)/(2n), by the entropy chain rule. From a fixed initial edge, distinct such walks have distinct endpoints: a repeated vertex or two diverging paths with the same endpoint would give a cycle of length at most 2r<g. All steps of H cross rows. The displacement count above bounds the endpoint set by 2^D times (r+D choose D), giving the stated inequality. This uses the nonbacktracking counting method of [Alon, Hoory and Linial](https://doi.org/10.1007/S003730200002).

For fixed k,L the bound is O(log(g)/g). This controls the paths actually drawn along the rows. As an abstract graph every quartic input already has a spanning 2-factor, and breaking each cycle once yields a path cover with at most n/g components. Thus minimum abstract path-cover size alone cannot contradict the row bound. An unrestricted drawing may use arbitrarily many rows.

### A polynomial row lower bound with unrestricted row assignments

For every sufficiently large even n there is a connected cubic graph on n vertices such that **every** proper drawing on L parallel lines using k slopes satisfies kL ≥ c n^(1/6), for an absolute c>0. Same-line edges are allowed. Yet four slopes suffice for this graph by the [subcubic drawing theorem](https://arxiv.org/abs/1106.1973). This counting argument selects a family and makes no assertion about the row requirement of a particular prescribed cover.

To count the possible labeled graphs, rotate the rows to horizontal and order vertices by row, then left to right within each row. Encode the permutation of labels and the breaks between nonempty rows in at most n!·2ⁿ ways. In three slots at each vertex, record one symbol per incident edge and fill unused slots with a blank. For a horizontal edge specify left or right. For any other edge specify the other row and the global index of the edge direction. This gives at most (kL+3)^(3n) records for a fixed order and breaks, without recording any coordinates. Horizontal neighbors must be consecutive in their row. Between two specified rows, edges of one specified slope form a matching in the same left-to-right order on both rows: the two endpoint abscissae differ by a constant. The lists of participating vertices therefore reconstruct those edges uniquely.

For the lower count put n=2m. Choose a labeled Hamilton cycle in (n−1)!/2 ways, with a deterministic starting vertex and orientation for each cycle. Match its first consecutive half bijectively to its second half. Only two cycle edges go between halves, so at least m!−2(m−1)! matchings give a simple cubic graph. Each graph can arise at most 3ⁿ times: specifying at every vertex which incident edge is omitted from the cycle determines both the cycle and the matching. For m≥4 this yields at least (n−1)!m!/(4·3ⁿ) distinct connected labeled cubic graphs.

The encoding also bounds the union of all possibilities with kL≤B by n!·2ⁿ·(B+3)^(3n) times n²: there are at most n choices for L and, for B≤n, at most n choices for k. Set B=c n^(1/6). Since m!≥(m/e)^m, taking c sufficiently small makes the encoding count strictly smaller than the cubic count for all sufficiently large n. A graph outside the encoding satisfies the claimed tradeoff. This is related to counting monotone layouts; the decoding here uses equal displacements between parallel rows. [Dujmović, Sidiropoulos and Wood, *Layouts of expander graphs*](https://research.monash.edu/en/publications/layouts-of-expander-graphs/)

There is also a connected quartic example on 2n vertices with the same tradeoff and ordinary slope number at most five. Take two copies of the cubic graph and match corresponding vertices. Restriction to either copy preserves the row and slope upper bounds. Draw the second copy as a translate of a four-slope drawing of the first and use the translation direction for the new matching. A generic translation avoids coincidences and mixed vertex–edge incidences: exclude the lines that put a vertex on an old edge line of the opposite copy, and exclude translation directions parallel to any difference between distinct original vertices. Hence these row lower bounds coexist with a uniform bound for ordinary drawings of the very same examples.

### Direct count within the quartic reduced class

For n=8s sufficiently large, there is a bipartite simple graph on n vertices which is the edge-disjoint union of two Hamilton cycles and for which every drawing satisfies kL ≥ c n^(1/4), with c>0 absolute. Here L counts nonempty parallel rows of any chosen orientation and k counts edge directions. Such graphs are 4-edge-connected since each Hamilton cycle contributes at least two edges to every nontrivial cut.

Fix eight disjoint labeled sets Aᵢ,Bᵢ of s vertices each, indexed modulo four. For each h=0,1,2,3 and i choose a bijection from Aᵢ to Bᵢ₊ₕ and add its matching edges. This yields (s!)¹⁶ distinct simple 4-regular graphs: the two endpoint groups identify the bijection that supplied each edge. The edges from h=0,1 project onto one eight-cycle of groups. Following this cycle once induces a permutation of the starting group. With seven of its bijections fixed, varying the eighth gives every permutation exactly once, since the other seven compose with it or its inverse by bijections. The lifted subgraph is a Hamilton cycle precisely when this permutation is an s-cycle, so a fraction 1/s of choices work. The same argument applies independently to h=2,3. There are thus (s!)¹⁶/s² labeled graphs having both Hamilton cycles.

For quartic graphs the row encoding above uses four incidence slots per vertex. Allowing all integer pairs k,L with kL≤B≤n gives at most n² n! 2ⁿ (B+3)^(4n) labeled graphs. Use s!≥(s/e)^s and n!≤nⁿ. Taking B=c n^(1/4) with a sufficiently small constant makes this upper count strictly smaller than (s!)¹⁶/s²; indeed (s/e)^(16s)=(n/(8e))^(2n). A graph outside the encoding gives the assertion.

This exponent applies directly to the reduced class of entry 17. The argument supplies no upper restriction on L in a drawing minimizing k. In fact one can always choose a projection with distinct vertex coordinates and use n rows. With that choice the displayed inequality gives no growing lower bound on k alone.

### Excluding components with boundedly many abelian symmetry orbits

Fix b≥1. All finite connected graphs of maximum degree four admitting an abelian group of automorphisms with at most b vertex orbits share one finite palette. The group and graph can vary, and vertex stabilizers may be nontrivial. In particular this covers all connected regular abelian covers of a fixed finite graph of maximum degree four, independently of the number of sheets.

Choose representatives xᵢ of the orbits. For each neighbor of each representative, write that neighbor as g xⱼ for some group element g and store one such g. There are at most 4b stored elements. From a vertex written a xᵢ, every neighbor is a g xⱼ for one of the stored transitions at i, since a is an automorphism. Thus every vertex in a radius-r ball can be written as the starting multiplier times a word of length at most r in the stored elements applied to some representative. Commutativity makes the multiplicity of each letter sufficient to determine the group element. Consequently every such ball has size at most b(r+1)^(4b). This polynomial is bounded by a fixed power of r for r≥2. The polynomial-growth criterion above supplies the claimed common palette. For a regular abelian cover the deck transformations act transitively on each fiber, giving at most the order of the base graph in orbits.

Hence for every fixed b, boundedness on the full quartic class is equivalent to boundedness on unions whose components have more than b orbits under **every** abelian automorphism group. In the reverse direction draw all discarded components with the common palette just proved, all retained ones with their assumed bounded palette, and translate into disjoint boxes. This exclusion can be applied within the [K₄-free, 4-edge-connected reduction](combined-reduction.md) as well.

The eight-group construction above consists of covers of K₄,₄: each vertex is matched exactly once to each neighboring group. Being a cover places no abelian hypothesis on its sheet permutations. Likewise, drawing a common cover of those graphs does not descend through the covering maps by the [section and centroid tests](cover-descent.md).

### Nilpotent actions and uniformity in the class

The same exclusion holds for symmetry groups of any **fixed nilpotency class at most c** and any fixed orbit bound b. To see the uniformity, use the same list of at most d=4b transitions. The subgroup they generate is a quotient of the single free nilpotent group of rank d and class c, padding the transition list with identities if necessary. Explicitly, map the free generators to the transitions; the (c+1)st lower central subgroup maps to the identity, so this map factors through the free nilpotent quotient. Each radius-r graph ball therefore has size at most b times the radius-r word ball in that fixed group with its standard generators and their inverses. The latter has polynomial growth by [Bass's theorem](https://doi.org/10.1112/plms/s3-25.4.603). Both its exponent and its multiplicative constant are uniform in the graph. The earlier growth criterion supplies a single palette for the entire class. If the acting group instead contains a subgroup of index at most I and class at most c, that subgroup has at most Ib vertex orbits by coset decomposition. This gives the same conclusion for fixed I,b,c.

Uniformity in c matters to this proof even for one orbit and two generators. For each integer r≥2, form the algebra of noncommuting polynomials in X,Y over the two-element field with all words of length greater than r set to zero. Let J be its ideal of elements with zero constant term. The group 1+J is finite of order a power of two, since every 1+u has inverse given by the truncated geometric series and the map u↦1+u is a bijection. In particular it is nilpotent. Take the subgroup generated by 1+X and 1+Y, and its undirected Cayley graph in these generators. This graph is connected and simple quartic: neither generator squares to one, and their distinct degree-one terms distinguish the two inverse pairs. Its nilpotent group acts transitively. Each positive word of length r in the generators has as its homogeneous degree-r term the corresponding single word in X,Y. All 2ʳ such products are distinct, so the radius-r ball has at least 2ʳ vertices. No uniform polynomial ball bound holds for these graphs. Their ordinary slope numbers are not determined by this construction.

These truncated-polynomial Cayley graphs in fact have girth strictly greater than r. To verify this for inverse steps as well, write a nonempty freely reduced word of length at most r in maximal alternating syllables with signed exponents e₁,…,eₜ. In characteristic two the first positive degree of (1+X)^e is a=2^v₂(|e|), and its coefficient there is one. Indeed (1+X)^a=1+X^a, and raising this unit to the odd integer e/a preserves the linear coefficient in X^a, including for a negative power. The identical argument holds for Y. Select this first nonconstant term from every syllable. The resulting word in X,Y has t runs and total degree at most the sum of the |eᵢ|, hence survives truncation. Omitting even one syllable yields fewer than t runs, and selecting all syllables forces the length of each run separately. Thus this monomial occurs once and the product differs from one. Any simple cycle would supply such a freely reduced relation. Conversely, the order of 1+X is the smallest power of two greater than r, by repeated squaring. Its cycle gives an upper bound on girth by the same power.

It follows that if these graphs are drawn on a fixed number L of independent parallel rows, their required number of directions grows at least linearly in r by the row bound above. Such row drawings do exist: the sum modulo two of the coefficients of X and Y defines a homomorphism to the group of order two which changes on each generator step. Put the two resulting vertex classes on separate lines. The girth and row arguments leave the freely placed straight-line problem unresolved.

For r=2 the original Cayley graph has ordinary slope number exactly four. The [integer certificate](truncated_quadratic.py) enumerates the subgroup generated by right multiplication by 1+X and 1+Y, starting at the identity. It obtains 32 elements and 64 undirected edges. The listed positions use the horizontal, vertical and two diagonal directions. Run `python3 truncated_quadratic.py` from the problem folder to test every edge against every other vertex. Four directions are necessary at a uniquely exposed vertex of this quartic graph. The certificate draws the base group elements directly. The cases of unbounded truncation degree remain unresolved.

### Why bounded-degree truncation maps cannot supply all coordinates

Write Gᵣ for the two-generator subgroup above. Its nilpotency class is exactly r. For the upper bound, in the truncated algebra the subgroups 1+Jⁱ and 1+Jʲ commute modulo 1+Jⁱ⁺ʲ. Indeed their products in either order agree modulo Jⁱ⁺ʲ, and units remain units in that quotient. Thus the ith lower central subgroup of Gᵣ is contained in 1+Jⁱ, and Jʳ⁺¹=0.

For the reverse bound let a=1+X, w₁=1+Y, and wᵢ₊₁=wᵢ⁻¹a⁻¹wᵢa. For 1≤i≤r the first nonconstant term of wᵢ is a homogeneous polynomial Pᵢ of degree i containing Y followed by i−1 copies of X with coefficient one. Start with P₁=Y. The identity
wᵢ₊₁−1=wᵢ⁻¹a⁻¹(wᵢa−awᵢ)
shows that the degree-(i+1) term is PᵢX−XPᵢ when i<r. Only the first summand contributes the indicated word starting with Y. The leading term therefore survives and wᵣ is a nonidentity member of the rth lower central subgroup.

In particular, for r>c every group homomorphism from Gᵣ into a group of nilpotency class at most c sends w_(c+1) to the identity. Any tuple of such maps therefore assigns identical values to two distinct vertices, the identity and w_(c+1). Even allowing different homomorphisms and arbitrary postprocessing of their values cannot turn bounded-class quotient drawings into an injective placement of Gᵣ. For example, combining any number of homomorphic images in the 32-vertex quadratic group fails already at truncation degree three. This obstruction concerns coordinate constructions that factor through group homomorphisms. It leaves arbitrary vertex placements available.

The cubic truncation also has ordinary slope number exactly four. Reducing its coefficients to degree two collapses the 128 elements onto 32, with four elements per fiber. To obtain distinct coordinates, assign horizontal and vertical directions alternately to positive X steps according to the source's X coefficient; for positive Y steps use slopes +1 and −1 according to the source's Y coefficient. The linear parallelism equations on 256 coordinate variables admit integral placements. The [certificate](truncated_cubic_points.txt) records one such placement by element mask, numbered in increasing word length and lexicographically within each length. Run `python3 truncated_quadratic.py` from this directory: the [replay](truncated_quadratic.py) generates the subgroup and its edges, and checks every vertex against every nonincident segment. This directly verifies the four-direction upper bound on the base. The exposed-vertex argument gives equality.

### The alternating edge coloring at every truncation

The four colors used in the cubic certificate have a regular color-preserving action at every truncation r≥2. In particular, the construction that takes a synchronized orbit of copies of this same colored graph, with any prescribed starting vertices, produces just another copy of the graph. It cannot by itself extend the cubic certificate to a larger truncation.

Write a=1+X and b=1+Y. Let ε(g) be the pair of linear coefficients of g, in the two-dimensional vector space over the binary field. Multiplication adds these pairs. For each bit pair u define σᵤ by inverting a if its first bit is set and inverting b if its second bit is set, leaving the other generators fixed. These substitutions really are automorphisms: substitute a⁻¹−1 for X or b⁻¹−1 for Y in the truncated algebra. Both replacements have zero constant term, so the discarded ideal of words of degree greater than r is respected. The substitutions commute, square to the identity, and preserve linear coefficients.

The bijection Tₕ(g)=h σ_ε₍ₕ₎(g) preserves the alternating colors. For example the two X colors at vertex g take the steps a and a⁻¹ in an order determined by the first bit of ε(g). Applying Tₕ reverses those steps precisely when the first bit of ε(h) flips that order at the image vertex. The same holds for Y. Moreover TₕTⱼ is the map indexed by h σ_ε₍ₕ₎(j), since σ preserves the linear coefficients. The maps thus form a finite group of permutations, and Tₕ(1)=h gives a regular action. Every color-preserving map commutes with taking the unique neighbor of a specified color. Consequently the orbit under synchronized color steps from a tuple (h₁,…,hₜ) consists exactly of (Tₕ₁(g),…,Tₕₜ(g)) as g ranges over the original graph. It has its original order regardless of the number of factors.

For r=3 a direct check of the published integer positions gives exactly two points on each of the 256 edge lines. Thus even the stronger line-clearance property needed for synchronized drawing products holds in this control. The obstruction here is the order of the synchronized orbit.

The fourth truncation has ordinary slope number **exactly four** as well. Its 8,192 vertices project to the cubic truncation in 128 fibers of 64. Write an element as the bitwise sum of a selected representative and a degree-four correction. Such corrections are central and add as binary vectors: products of a positive-degree term with a degree-four term vanish. Right steps between representatives therefore change the correction by a fixed binary shift, regardless of the starting correction.

The [exact replay](truncated_quartic.py) chooses representatives by traversal, labels the correction group by six binary coordinates, and uses the alternating coloring above. For each binary character χ it solves a rational homogeneous system with one unknown planar vector vᵢ per base vertex. A step from i to j of shift h and prescribed direction d imposes det(d,χ(h)vⱼ−vᵢ)=0. Evaluating this solution on fiber coordinate z as χ(z)vᵢ respects the step, since χ(z+h)=χ(z)χ(h). Add the 64 solutions and clear denominators. The fixed seed in the replay chooses free coordinates; validity is checked deterministically on the resulting integers.

Run `python3 truncated_quartic.py` from this directory. The verification traverses the quartic truncation from the identity, checks all 16,384 edges against their prescribed directions and checks that all 8,192 positions are distinct. In each direction there are 4,096 occupied lines with two vertices per line, excluding every nonincident blocker. The exposed-vertex lower bound supplies equality. This computation certifies degree four of the truncation parameter. A bound independent of that parameter remains open.

### An exact test for lifting the supporting-line property

Let a connected base have a proper edge coloring by four matchings, each meeting every vertex. Suppose it has a drawing assigning distinct directions d₁,…,d₄ to those colors, in which each line supporting an edge contains just its endpoints. Consider a cover with fibers indexed by a binary vector space V. Across an edge ij, the lifted matching takes (i,z) to (j,z+hᵢⱼ) for a fixed shift hᵢⱼ. This includes successive truncation maps. One can decide whether the cover also has a drawing with the same **assigned** directions and the same supporting-line property by testing character spans on the base.

For each character χ:V→{±1}, let Wχ be the real solution space of the equations det(d,χ(hᵢⱼ)vⱼ−vᵢ)=0, one per base edge with its assigned direction d. At vertex i and direction d mark χ if the linear functional det(d,vᵢ) is nonzero somewhere on Wχ. The exact condition is that **at every i,d the marked characters span the whole binary dual space**.

Indeed the Walsh expansion of an arbitrary placement is p(i,z)=Σχ χ(z)vᵢ,χ. Multiply by a character and average over V to recover its coefficient. Character orthogonality then makes the lifted direction equations equivalent to v·,χ belonging to Wχ separately. If the marked characters at i,d do not span, a nonzero shift z₀ annihilates them all. For every admissible placement the two points (i,0),(i,z₀) have equal normal coordinate in direction d. They either coincide or share the edge line of the first point with its neighbor in a different base fiber. This contradicts the required drawing conditions.

Conversely, for every distinct pair of positions in the same fiber and each d, the difference of their normal coordinates is a nonzero linear functional on the product of the mode spaces: some marked character distinguishes their indices. Choose mode vectors outside the finite union of the resulting proper hyperplanes. Add a small multiple of the resulting placement to the original base drawing pulled back to the cover. In distinct fibers whose base points have different normal coordinates, sufficiently small perturbation preserves the inequality. If distinct fibers have the same base normal coordinate, they are paired by the corresponding base matching, by the supporting-line hypothesis. Each point in the first fiber has the same normal coordinate as its prescribed neighbor in the second. Within-fiber separation makes this neighbor unique. Taking the perturbation small also keeps vertices of different base fibers distinct. This proves sufficiency.

The [fourth-truncation replay](truncated_quartic.py) tests this condition from below by checking the span of characters with a nonzero normal component in its particular rational solutions, for all 512 base vertex/direction pairs. In fact the replay extracts six independent characters whose sampled normal components are nonzero at every one of the 512 pairs. Those six modes already suffice in the generic perturbation proof. It checks the final integer drawing separately. A failed span test using only one sampled vector per character would require testing the full spaces for necessity. This criterion concerns drawings with clear supporting lines and a fixed coloring. Ordinary slope number permits other colorings and collinear vertices outside edge segments.

### All intermediate binary quotients of the fourth truncation

Keep the four alternating color assignments and their four basic directions fixed. Of the 2,825 subgroups K of the six-dimensional binary fiber V of G₄→G₃, exactly **1,666** quotient Cayley graphs G₄/K admit a drawing respecting the assignments. This count is by subgroup, so isomorphic abstract graphs can be represented more than once. Every successful case admits clear supporting lines. In each of the other 1,159 cases even distinctness of vertex positions fails under the assignments.

| Dimension of V/K | Admit | Exclude |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 27 | 36 |
| 2 | 245 | 406 |
| 3 | 763 | 632 |
| 4 | 567 | 84 |
| 5 | 62 | 1 |
| 6 | 1 | 0 |

To verify, use the dual subspace U consisting of characters trivial on K. These are exactly the modes that descend to the quotient. Rational row reduction on the cubic base finds that 36 of the 63 nontrivial characters have zero solution space. For each of the other 27, an explicit rational solution has nonzero normal component at every base vertex for every color. Thus for every U the drawing exists if those of the 27 characters in U span U, by the lifting criterion. If their span is proper, all solutions on this quotient factor through a smaller fiber, since *all* remaining nontrivial modes vanish identically. A common nonzero shift then fixes both coordinates at every fiber point. This proves the stronger collision claim.

The [replay](truncation_quotients.py) enumerates the binary subspaces, checks dimensions of the mode spaces using exact elimination and checks each positive witness. The single excluded dimension-five case is a 4,096-vertex quotient of the four-slope 8,192-vertex example. This exhibits failure of descent for the inherited coloring. Its ordinary slope number may still be four with different assignments. The calculation ranges over quotients between the third and fourth truncations and gives no test outcome for the fifth.

### Varying the four assigned directions

Among the 36 excluded double covers, **at least seven still force vertex collisions for every choice of four distinct directions assigned to the four inherited colors**. For the other 29 the argument below only restricts possible choices to a finite set up to a linear change of plane coordinates.

Normalize the first three ordered directions to horizontal, vertical and slope one using the projective action of invertible linear maps on directions. Write (u,v) for a nonzero representative of the fourth. For a nontrivial character χ of the six-dimensional fiber, its double cover corresponds to the dual subspace {0,χ}. Distinct points over the same base vertex require a nonzero χ-mode. The mode matrix has 256 columns and 256 rows, of which exactly 64 correspond to edges of the fourth color. Its determinant is a homogeneous binary polynomial of degree 64, since precisely these rows are linear in u,v. For every one of the 36 characters of full rank at (1,−1), this polynomial is nonzero, and at most 64 projective parameters can admit the required mode.

At a parameter where the matrix has nullity d, the determinant vanishes to order at least d. Indeed in a local affine chart, use constant invertible row operations to make d rows zero at that parameter. Each of these rows then contributes a factor of the local parameter difference. This also works in the reciprocal chart for the vertical direction. Evaluate the nullities when the fourth direction coincides in turn with each of the first three. For seven characters the three nullities sum to 64. All roots of the determinant are then accounted for by collisions of directions. The χ-mode is zero for every quadruple of distinct directions, forcing the two vertices over each base point to coincide. Each excluded double cover here has 256 vertices; the count is by character and permits repeated abstract isomorphism classes.

Run `python3 truncation_pencils.py` from the problem folder for the [exact rational rank computations](truncation_pencils.py). This removes the numerical palette restriction on those seven tests. The coloring is still prescribed, so it supplies no lower bound above four for the freely drawn graphs.
