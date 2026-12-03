# Arbitrary sequences of vertex truncations have a common slope bound

At a degree-four vertex v, replace v by a K₄ and reattach its four incident edges to four distinct vertices of the new clique. Call this a truncation. The vertex for the next truncation can be chosen anywhere, including inside a previous replacement.

**If the starting graph has a proper drawing with a palette S of k directions, all its iterated truncations have proper drawings in one palette of at most k² directions.** This palette depends only on S. There is no factor depending on the number of operations, their order, the sizes of the drawings, or the number of components.

## The local operation

On the unit circle take the two unit vectors in each of the k directions. Use all directions of chords among these 2k points as the enlarged palette. Antipodal chords give S itself. Two distinct axes give at most two further directions, since opposite chords are parallel. The total is at most k+2 binom(k,2)=k².

When an original vertex is truncated, put its four new points a small equal distance along the four outgoing rays of its current incident edges. Those rays are distinct even if two of the lines coincide. All four points are distinct and no three are collinear. The old incident edge segments are shortened along their original lines. The directions of all the new clique edges belong to the enlarged palette.

Record at each of the four points its position in this four-point template. Three incident edges correspond to the other three template points. The fourth is the inherited external edge. A replacement at the far end of any of these edges can change the identity of its neighbor; it preserves the edge's line and its outgoing ray.

When a *created* vertex is truncated, place the vertex assigned to its inherited edge right at its current position. For its other three edges place the assigned vertices on their outgoing rays using a small positive homothetic copy of the recorded template centered at the current point. The four new points thus form a copy of a clique already drawn. All six internal directions are reused. Each new point now receives its own record of this clique with its reattached old edge distinguished. This rule also works after any number of replacements at former siblings since it uses their recorded displacements and the unchanged outgoing rays.

For either operation take a disk about v avoiding all other old vertices and all nonincident segments. Use a scale small enough to stay in the disk and short of every old neighbor. Every reattached segment is contained in its old segment, and the new internal segments are clear by the absence of collinear triples. A moving port is the only new point on its outgoing ray apart from a possible point at the old origin, which lies behind it. For a stationary port the other three rays are distinct from its inherited outgoing ray. These facts exclude all blockers at the replacement. Induction proves the theorem.

## Reduction of the full degree-four question

For connected or disconnected simple quartic inputs, contract any K₄ whose four external neighbors are distinct and outside the clique. This produces a smaller simple quartic graph. Continue until no such clique remains. Reversing the contractions is exactly a sequence of truncations. Consequently a universal bound k for finite unions of the resulting quartic graphs implies a bound k² for all finite quartic graphs. The converse is immediate by inclusion. The [regularization reduction](lean/README.md) extends the equivalence to maximum degree at most four. Bounds may let the palette depend on the input, including the entire union for disconnected inputs.

The same argument has a sharper form when every original vertex already belongs to a K₄. At the outset, choose one incident clique as its template and mark the fourth edge as inherited. Then even the first round uses only S. This applies, in particular, to all the [quartic graphs with no admissible split](splitting.md). Their common palette of at most 67 directions works for all arbitrary sequences of truncations of those graphs as well.

Run `python3 truncations.py` for a rational replay with repeated replacements at neighboring and descendant vertices. The construction and induction prove the uniform bound. The subfamily with no contractible K₄ still contains every triangle-free quartic graph, and the existence of an absolute bound there remains unresolved.

Nazeeh Abdul-Hadi selected the question and drawing conventions. Codex developed the template construction, the reduction and the replay. This theorem has a written proof; the rational replay checks a finite example.
