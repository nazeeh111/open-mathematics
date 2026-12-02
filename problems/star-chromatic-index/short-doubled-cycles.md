# Doubled edges on short cycles

**Partial result, 2 December 2026.** A smallest counterexample to the subcubic star six-edge-coloring conjecture cannot have a doubled edge on a simple cycle of length three, four or five. A more general reduction below uses the colors locally available at two terminals. The length bound is sharp for extending a prescribed exterior coloring in this reduction: a length-six example fails even though the shorter graph has a star six-coloring.

The [problem board](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) still displayed an open theorem and an unfilled proof before this attempt. The [seven-color theorem](https://arxiv.org/abs/1011.3376), the [work on critical subcubic multigraphs](https://arxiv.org/abs/1701.04105) and the [Halin-graph result](https://doi.org/10.3934/math.2026124) give the context. No priority is claimed.

## Restoring a doubled edge

Consider x–u–v–y with two copies of uv. Delete u,v to obtain the exterior E. First suppose x and y are distinct. Form a smaller graph by adding a single new vertex w with edges xw and wy to E. Fix a star six-edge-coloring of this graph. We retain its coloring on E and may change the colors at the two new attachment edges.

Write L for the colors of the exterior edges incident with x, called its flanks. Let S be the colors allowed on a single new pendant edge at x while preserving the coloring of E. For p in S, let A(p) contain the color t of a flank xh if another edge at h has color p. Put f(p)=|A(p)|. Use R,T,B(q),g(q) for the corresponding data at y. The two-edge path xw,wy supplies a pair of distinct choices in S,T which remain valid when w is split into two leaves. Indeed a new alternating path between the leaves would project to a forbidden four-cycle in the shorter graph.

For different choices p,q that work together on the two pendant edges, the allowable colors of a single middle edge are precisely the colors outside **{p,q} ∪ A(p) ∪ B(q)**.

Any two distinct allowable colors work on the parallel pair. An internal middle edge on an alternating four-edge window would need equal flanking stub colors. A terminal middle edge on such a window would be followed by a stub, a flank of the same color as the middle edge, and an exterior edge of the stub color. Conversely each such active flank produces a simple forbidden path: the last edge cannot be parallel back to the terminal since its color is legal on the stub. A simple four-edge path or cycle cannot use both middle copies.

For equal choices p=q, membership in both domains makes the two pendant edges jointly legal. A four-edge path with both at its ends could not alternate with equal end colors. The parallel pair now requires two distinct colors outside {p} ∪ L ∪ R. Every flank color creates an alternating window across both stubs, including a four-cycle if the flank itself joins x and y. Conversely every window containing a middle edge is safe when these colors are avoided. Hence equal choices fail exactly when L,R are disjoint two-element sets.

## Counting the available choices

Let k=|L|≤2. At the far ends of its k flanks there are at most 2k choices of a next edge, counted separately for each flank. Each of the (6-k-|S|) forbidden nonflank colors r requires at least one such choice: a new pendant edge of color r could fail only through a simple exterior three-edge path colored t,r,t. Distinct forbidden colors consume distinct choices. Every active flank counted by f(p) consumes another choice of color p. Consequently, summing over all p in S gives **Σ f(p) ≤ 2k − (6 − k − |S|) ≤ |S|**.

The same bound holds at y. If equality holds in the last bound and the sum equals |S|, k=2, both far ends have degree three, and every one of the four choices is accounted for. In particular each forbidden nonflank color has exactly one choice of next edge and that choice must realize its three-edge witness.

For two individually legal distinct stubs, the only additional joint obstruction is a two-edge exterior path x–h–y with colors q,p in that order. It requires both selected weights to be positive and q to be a flank color at x. This observation allows the counting argument to include short cycles and parallel edges.

If neither terminal has a weight-zero option, averaging forces every weight to be one. The pair provided by the shorter path then excludes at most four middle colors and extends. Otherwise take a weight-zero option p at x, exchanging terminals if necessary. Every q in T different from p works with it: there is no joint obstruction and g(q)≤2. Thus failure forces T={p}. The shorter path supplies a distinct choice r at x. For every such r, the pendant pair r,p is jointly legal because p is legal at x and hence is absent from L. To fail, f(r)+g(p) must exceed two. The averages now force g(p)=1, f(r)=2 for every alternate r, and exactly one such alternate.

In summary, **failure occurs exactly in the following case**, up to exchanging terminals. The domains are S={p,r} and T={p}, the weights are f(p)=0, f(r)=2 and g(p)=1, the four flank colors are distinct, and the single active flank in B(p) differs from r. Necessity of the last two conditions follows by testing p,p and r,p respectively. They also suffice to rule out both assignments. Both terminal counts attain equality.

## The short-cycle reduction

In the exceptional case x,y cannot be adjacent, since their common edge color would belong to both L and R. Nor can they have a common neighbor h in E. Let xh have color t and yh color s. On the singleton side y, the continuation yh,hx has second color t, which is neither in R nor the legal color p (p is legal at x). By equality in the count it is the unique continuation for forbidden color t. It must realize a blocking path colored s,t,s out of y. That requires an s-colored exterior edge at x, impossible since s belongs to R and L,R are disjoint.

Thus any coloring of the shorter path graph extends after choosing the stub colors anew whenever x and y have exterior distance one or two. In a minimum-order counterexample the shorter graph has a star six-coloring. This excludes doubled edges on four- and five-cycles. The equality condition also excludes an exterior neighbor of either terminal of degree at most two in E.

For a triangle, x=y has at most one exterior edge. Color E by minimality. If there is one flank t, at most two further colors are forbidden on a pendant stub by paths colored t,r,t, so at least three choices are legal. With no flank all six are legal. Use two distinct legal colors for the stubs and two more for the parallel edges outside the stub and flank colors. A forbidden simple four-edge window using a middle edge could only leave the triangle through a stub and that flank, whose color differs from the middle color. This covers the coincident-terminal case.

## Length-six fixture and verification

The [replay](stub_choices.py) supplies a connected exterior with terminal distance three. The compressed path has colors 1,0 and even accepts an extra pendant edge of color 5 at its center. Its left domain is {0,1}, with active sets empty and {2,3}. Its right domain is {0}, with active set {4} and flank colors {4,5}. These data realize the exceptional case. Run `python3 stub_choices.py` to check both domains, the compressed coloring, and all 1,296 assignments to the four replacement edges. Changing only the exterior edge (0,2) from color 2 to 0 permits stub colors 2 and 0 and middle colors 1 and 3. The replay checks this global witness directly.

[StubChoices.lean](StubChoices.lean) verifies the finite weight classification by compiled Boolean reduction on simultaneously normalized six-color tables. Its statement checks that, when a distinct pair exists but none has weight sum at most two under the two mean bounds, the domains and weights are exactly the exceptional pair described above. The graph-level joint-legality argument is separate and is supplied in the proof. Lean 4.19.0 reports propext, Lean.ofReduceBool and Quot.sound. An independent Codex reviewer checked the domain count, the joint-pendant issue and the short-cycle argument, including parallel edges. The universal conjecture remains open for configurations beyond these reductions.

Nazeeh Abdul-Hadi specified the conjecture, sources and verification and publication conditions. OpenAI Codex developed and reviewed the reduction, found the fixed-exterior obstruction and implemented the checks.
