# Separating triangles that every Hamiltonian path must cross

A path construction that cuts a convex polytope at its separating triangles can fail even if the pieces form a chain, each octahedral piece has a Hamiltonian cycle, and the triangulation of every piece can be chosen freely. With m octahedra and two tetrahedral end caps, there are m+1 triangular sections. Every Hamiltonian vertex tetrahedralization must omit at least ⌊(m+1)/2⌋ of these triangles as faces. This bound is attained for every m.

## A convex rational realization

Use m≥1. Put V₀=(1,0), V₁=(0,1), V₂=(−1,−1). The three vertices of ring j have planar coordinates (−1/4)ʲ Vᵢ and height zⱼ, where z₀=0 and zⱼ₊₁−zⱼ=16⁻ʲ. Use rings 0 through m. Consecutive rings span an octahedron. Its three opposite pairs connect equal indices and all three segments pass through the axis at fraction 4/5 of the height interval. Place end caps beyond the outer rings by stacking one point very close to each ring centroid, on the axis.

Here are the support checks ensuring the chain is convex. Fix chamber j. Normalize its first ring to Vᵢ and its height interval to 0≤t≤1. For each i let Lᵢ be the linear form taking value 1 at Vᵢ and −1/2 at the other two vertices. The six lateral facet inequalities are

−1/2 + t/4 ≤ Lᵢ ≤ 1 − 7t/8.

Each equality plane contains three of the six vertices. On a subsequent ring at offset d≥2, the absolute value of Lᵢ is at most 4⁻ᵈ≤1/16, and t=(16/15)(1−16⁻ᵈ)<16/15. The upper bound is greater than 1/15 and the lower bound less than −7/30. On a preceding ring at offset −s, s≥1, the absolute value is at most 4ˢ and t=−(16/15)(16ˢ−1). Already (1/2)+(4/15)(16ˢ−1)>4ˢ for every s≥1, and the upper bound is larger still. Thus every lateral triangle strictly supports all other rings. The end triangles support the entire hull by height. These 6m+2 triangular facets exhaust the facets of the 3(m+1)-vertex hull by Euler's bound. Stacking the two end caps adds only the intended tetrahedra. Each intermediate ring is the entire horizontal section there, as follows from the lateral inequalities of its adjacent octahedron at that height. The 3m+5 vertices are all extreme.

## The obstruction applies across all tetrahedralizations

Call a ring retained if its triangle is a face of the mesh. Its three edges are exposed polytope edges and its entire triangle is the section. No cell can cross a retained ring, so exactly one dual edge joins the cells on opposite sides. Suppose two consecutive rings are retained. Each cuts off a nonempty outer region, even at an end of the chain because of its tetrahedral cap. A spanning dual path must traverse each of the two bridges once and in between must visit all the cells of the intervening octahedron. Its ends in that octahedron are prescribed by the two ring faces.

Every tetrahedron on the six octahedron vertices contains an opposite pair. The three opposite segments meet in their interiors, so a conforming tetrahedralization uses exactly one of them. Coverage forces the four tetrahedra around that segment. Their dual is a four-cycle. The two opposite ring facets use opposite rim edges and hence have opposite supporting cells in that cycle. A spanning path of a four-cycle has adjacent endpoints. This excludes every filling of the isolated chamber. [Octahedral classification](../transversals/octahedron.md)

Consequently each consecutive pair of rings contains an omitted ring. The disjoint pairs (0,1), (2,3), … give the stated lower bound. A Hamiltonian cycle must omit every ring since it cannot traverse a bridge. Such a cycle exists on this family by the [tree-of-bipyramids construction](../descent/bipyramids.md). Thus the restriction on paths comes from how they traverse the polytope. The family itself satisfies the unrestricted conjecture.

## A path attaining the bound

Keep ring 0 and every even ring. Starting at the bottom cap, group consecutive octahedra in pairs. Label the three rings of a pair from 0 to 8 in the given cyclic order. One path between its two remote faces uses the following tetrahedra, each written as four vertex labels.

```text
0123  0135  0357  0567  0456  0468  0248  2348  0238  0378  0678
```

For the first pair the integer coordinates result from multiplying all three coordinates by 16. The [exact verifier](../hard-search/verify.py) checks a proper face-to-face covering, including all 55 pairwise intersections, and every path adjacency. Its sixfold volume is 19275. All later pairs are affine images under iterates of (x,y,z) ↦ (−x/4,−y/4,1+z/16). The first cell contains the bottom triangle and the last contains the top triangle. Thus consecutive paths join directly at an even ring. For even m, append the top cap.

For odd m the final octahedron and its top cap remain. Label the bottom and top of this octahedron a,b,c and u,v,w, with corresponding letters in ring order, and let T be the cap vertex. Take the four-cell fan around au, then flip the top ring uvw between the fan and the cap. The flip is valid since aT crosses the relative interior of the separating triangle. The six cells in order are aubc, aucv, aTuv, aTvw, aTwu, auwb. Their first cell meets the preceding path across abc. This construction omits exactly the odd-numbered rings, proving sharpness.

Run `python3 octahedral_chain.py` here to generate and verify capped chains of lengths 1, 2, 3, 8 and 9. Pass any positive lengths as arguments. The script chooses rational endcap heights at distance 16⁻ᵐ beyond each end ring. The lower cap's horizontal sections expand toward all higher rings, whose projections are strictly inside ring 0. Extending the upper cap down to an earlier ring at offset −s expands its projection by a factor at least 1+16ˢ, exceeding 2·4ˢ, which contains the earlier triangle even when reflected. Both cap vertices strictly satisfy the lateral inequalities by their zero planar coordinate and the bounds on t above (at the top tip t<16/15). This justifies the coordinate choice at every length.

The finite certificate and the geometric arguments here are outside the existing Lean formalization. Nazeeh Abdul-Hadi selected the problem and the all-tetrahedralizations criterion. OpenAI Codex developed this chain argument, found the pair certificate and ran the exact checks.
