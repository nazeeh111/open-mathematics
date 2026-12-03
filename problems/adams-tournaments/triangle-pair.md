# Two directed triangles with arbitrary edges between them

Suppose A and B are disjoint directed triangles in a tournament. Every vertex outside their union has uniform incidence to A and uniform incidence to B, with the two choices independent. **Some internal arc of A or B has a reversal that strictly decreases the total number of simple directed cycles.** All nine edges between A and B may be prescribed arbitrarily. The attachments to the exterior may distinguish the triples, so neither triple nor their union need be a module.

Label each triple in cyclic order. Encode the cross edges by nine bits, bit 3i+j denoting i → 3+j. The following three cases exhaust all 512 masks.

* For 482 masks, an internal arc on a triangle has no two-edge shortcut within the six vertices. Exterior uniformity prevents any exterior shortcut for this arc. The [path injection](structure.md) gives strict descent.
* For 12 masks, the cross edges form a perfect matching or its complement. An identification of two cyclic triples either preserves or reverses cyclic order. The [two matching proofs](orbit-pair.md) handle both.
* The other 18 masks comprise two orbits of nine under independent cyclic relabelings. Their least representatives are 102 and 110. For each there is a witness arc in each triangle. Reversing either witness removes eleven internal cycles. For every multiset of endpoint color pairs, the total number of disjoint internal path tuples with that multiset weakly decreases.

For the last case, root each cycle meeting the exterior at its least exterior vertex and prescribe the cyclic exterior list, occupied gaps, and start and end colors of their internal paths. Feasibility at each exterior boundary depends only on these colors. For any fixed ordered list of color pairs, its tuple count equals the multiset count divided by the number of different orders, because permuting the tuple permutes the gaps bijectively. Thus each feasible specification contributes a nonpositive change. The internal change of −11 gives strictness, and each of these witness reversals removes at least eleven cycles irrespective of the exterior.

The checker loops over every mask, checks the shortcut and matching conditions directly, and computes the least rotation for every remaining mask. For each remaining representative it recounts every cycle and every disjoint path tuple before and after each internal flip with the word-and-cuts enumeration. The primary count sums all cycle lengths and roots each internal cycle at its least vertex.

```sh
python3 triangle-pair.py | diff - triangle-pair.txt
```

[Checker](triangle-pair.py) · [Exact counts and witness labels](triangle-pair.txt)
