# Removing two vertices to obtain a transitive tournament

**Partial theorem.** If a finite nontransitive tournament becomes transitive upon deleting at most two vertices, there is a single reversal that strictly decreases its number of directed triangles and weakly decreases its number of simple directed cycles at every other length. The same conclusion holds whenever at least one cyclic strongly connected component has this deletion property.

Take such a component. Intercomponent edges have an acyclic condensation, so the count difference for an internal reversal is exactly the difference computed inside the component. A cyclic component has at least three vertices. Enlarge its deletion set to exactly two vertices, say `a,b`. Write the nonempty remainder as `v₁,…,vₘ`, with each edge going from the lower to the higher index. Put `Sᵢ = {x ∈ {a,b} : vᵢ → x}`.

Strong connectivity rules out `|S₁| = 2`, since then `v₁` would beat everyone. If `|S₁| = 1`, let `x` be the unique in-neighbor of `v₁`. The arc `x → v₁` has no two-edge shortcut, since no other vertex beats `v₁`. The vertex `x` itself has an in-neighbor `w` by strong connectivity, and `v₁ → w` since `w ≠ x,v₁`. Thus this arc belongs to a triangle.

It remains to consider `S₁ = ∅`. Some later set is nonempty, since otherwise the remainder has no edge to either deleted vertex. Choose the first such `Sⱼ`. The edge `vⱼ₋₁ → vⱼ` has no shortcut through a remainder vertex, by consecutiveness, and none through a deleted vertex, since `Sⱼ₋₁ = ∅`. Any `w ∈ Sⱼ` closes a triangle by `vⱼ → w → vⱼ₋₁`.

In both cases the [single-edge injection](structure.md#comparison-at-a-single-edge) gives the stated inequalities. This argument establishes an infinite subclass and makes no claim of priority.

## Extension to three deleted vertices

In a strongly connected tournament, any vertex `v` of indegree at most two guarantees a shortcut-free arc on a triangle. The indegree-one case is proved above. For indegree two write its in-neighbors as `x → y`. There is no shortcut on `y → v`, since the other possible last intermediate vertex is `x`. If `y` has an in-neighbor `w` distinct from `x`, then `v → w → y` closes the triangle. Otherwise `y` has indegree one and the preceding case applies to `y`.

Now take a strong tournament made transitive by deleting three vertices, with a nonempty remainder. If its first remainder vertex beats any deleted vertex, its indegree is at most two, so the preceding argument applies. Otherwise choose the first remainder vertex that beats a deleted vertex, which exists by strong connectivity. As above its immediate predecessor supplies the shortcut-free incoming arc on a triangle. Components of order three are covered by the two-deletion theorem. Thus the same length-by-length conclusion holds for deletion of at most three vertices.

The seven-residue example in [the round tournament argument](structure.md) is made transitive by deleting four vertices (keep residues 0,1,2). Every one of its edges has a shortcut. Thus four deletions already defeat this particular sufficient condition.

## Two transitive parts

More generally, in a strong cyclic tournament suppose some vertex has a transitive in-neighborhood. Choose such a vertex `v` of minimum indegree. Its in-neighborhood is nonempty. Let `y` be the last vertex in that neighborhood's transitive order. No intermediate vertex can give a shortcut on `y → v`, because every other in-neighbor of `v` beats `y`. If there is no return triangle, then no out-neighbor of `v` beats `y` either. In that case the in-neighborhood of `y` is exactly the in-neighborhood of `v` with `y` removed. This is transitive and smaller, a contradiction.

Consequently, the length-by-length theorem holds whenever the tournament's vertices can be partitioned into two transitive sets (dichromatic number at most two). Restrict that partition to a strong cyclic component. The first vertex in either nonempty part has its in-neighborhood entirely in the other part, hence transitive. This criterion allows both parts to have arbitrarily large size.
