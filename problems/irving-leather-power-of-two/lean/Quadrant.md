# Lean verification of the order-eight balanced-cut argument

## The finite sum

`QuadrantBound.lean` represents the five sizes of compatible cycles directly. The two extreme sizes contribute products of full quadrant counts. At sizes one and three, a cycle indexes a triple in each of two quadrants, with injectivity expressed by separate embeddings into `Fin 4`. At size two the count is a sum of four-factor products over one common cycle index type.

For each middle quadrant, at most two indices can have weight two and every other weight is at most one. There are at most six indices. The proof derives the fourth moment bound of 36. Applying the two-factor arithmetic–geometric mean inequality to `ab,cd`, to `a²,b²`, and to `c²,d²` proves the pointwise four-factor inequality. Summing shows the whole middle contribution is at most 36. The other four sizes admit square-sum bounds by the same two-factor inequality.

The two classification alternatives for the four-by-four quadrant are explicit theorem hypotheses. They give a local square score at most 116, or at most 100 if the full count is below ten. The theorems `bound268` and `bound260` certify the resulting total bounds. The correspondence between stable global matchings and the cycle products, the derivation of the embeddings and exceptional sets, and the finite classification are in the [quadrant argument](../quadrant-cut.md) and [deletion calculation](../quadrant-small.py).

## The occupied partner set

`QuadrantPartners.lean` proves the fixed-set assertion in the unbalanced markets used to define the four transitions. The matching embeds the short side into the long side. Its stability predicate says that any long-side agent preferred to one's current partner is matched to someone whom that agent prefers. With strict rankings this is equivalent to absence of a blocking pair when an unmatched participant accepts every partner.

The proof compares two stable matchings, g and h. Let S contain the short-side agents who prefer g. Every partner in g(S) must lie in h(S). Indeed, an agent in S wants this partner in h. Stability of h forces the partner to prefer their occupant in h. Stability of g then forces that occupant to prefer g. Injectivity and finiteness give equality of the two images of S. Every remaining h-partner is occupied in g by stability or is the same partner in both assignments. Interchanging g and h proves equality of the occupied long-side sets.

From the Lean folder, with the pinned mathlib dependencies available, run the two checks.

```sh
lake env lean QuadrantBound.lean
lake env lean QuadrantPartners.lean
```

Both files passed under Lean 4.19.0 with mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The five audited declarations list only `propext`, `Classical.choice` and `Quot.sound`.
