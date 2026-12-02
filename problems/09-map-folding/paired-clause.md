# Adjacent clause frames and a native Boolean wire

## Unmirrored frames

Place two copies of the 13-column type-2 frame consecutively with the same physical orientation. Transport every internal layer comparison to the corresponding crease of each copy. The right copy starts 13 columns later, so all its internal MV labels are complemented to compensate for the changed checkerboard parity.

Read three bits on each block in local columns 4, 5, and 8, with a bit equal to one when its top-row cell lies below its bottom-row cell. Write these two readouts as `(a,b,c)` and `(u,v,w)`. Each takes values in `D = {000,001,010,011,100,101,110}`. Let a plus sign mean the left seam endpoint is below the right endpoint and a minus sign mean the reverse. The three signs are listed in row order A, B, C.

| Seam directions | Seam MV bits | Exact condition on pairs in D × D | Admitted pairs | Exclusion clauses |
| --- | --- | --- | ---: | ---: |
| `-+-` | `111` | `b != c or v != w` | 40 | 156,361 |
| `+-+` | `000` | `b != c or v or w` | 43 | 156,364 |

In the first row, three words in D have equal last two bits, so the condition excludes nine pairs from the 49 in D × D. In the second row, the same three left words are forbidden precisely with right words 000 and 100, excluding six pairs. Both resulting relations are strict subsets of D × D.

## Reflected Boolean wire

In each local frame toggle every crease label incident to cell 8 or 18. These are cells `A_8` and `B_5` in width-13 row-major numbering. Place the left copy as written and reflect the right copy horizontally, retaining the rows and transporting the directed comparisons and marked cell pairs. Apply the same `-+-` seam in row order A, B, C. The left bits are read at global columns 4, 5, and 8. The reflected right bits are read at 21, 20, and 17, in that order.

The exact unrestricted relation is `000 → 000` and `100 → 100`. Thus the first bit is carried unchanged across the join and the other two bits are zero on both sides. The checker uses the 26-column MV grid and treats the six comparisons as readouts. It verifies both full stacks and an exclusion proof with 156,323 clauses.

## Finite verification

The [verifier](paired_clause.py) constructs the complete 26-column labels from the two copies' directions and the three seam directions. It builds a formula with 3,003 comparison variables for the 78 cells. Two clauses per triple exclude directed triangles so the comparisons define a strict total order. The other clauses enforce every crease direction and exclude both alternating orders for each same-page crease pair.

For each admitted pair, the verifier recovers a rank order and checks every comparison, crease direction, same-page pair, and readout. It then blocks every admitted pair in a fresh copy of the formula and requires a CaDiCaL LRAT proof and a successful replay through the proved Lean checker. The exclusion formula ranges over all six readout bits, including values outside D.

## Replay

Run from the problem directory with the [compiled LRAT checker](asymmetric-capped.md#replay).

```sh
python3 paired_clause.py --lrat-checker lean/.build/check-guard-lrat \
  --certificate-dir lean/.build/paired-clause
```

Pass `--variant wire` for the wire or `--variant seams` for both unmirrored joins. Pass `--solver PATH` to choose a CaDiCaL executable. The optional certificate directory retains the exclusion formulas, LRAT proofs, and JSON records of the checked witness orders.

## Testing the predicate on the opposite arm

A 26-column predicate can constrain its own two readouts. To use it in the midpoint reduction one would like it to constrain the two triples on the opposite arm. The following 56-column family tests that step directly. Keep the entire left half of the ordinary two-frame capped mirror. On the right keep the two outer cap columns and replace the remaining 26 columns by a reflected pair of type-2 frames. The table gives the internal construction of that pair *before* reflection. For the last two cores also reflect the second frame across the rows and reverse its rank arrows. In each row try every direction assignment on the three center hinges and the three hinges between the replacement and its outer cap. Exactly four of the 64 assignments satisfy Maekawa parity at all grid vertices.

| Right core | Second frame before reflection of the complete pair | Inner three signs before reflection | Full left projection | Empty projection |
| --- | --- | --- | ---: | ---: |
| 0 | Unchanged | $(-,+,-)$ | 2 | 2 |
| 1 | Unchanged | $(+,-,+)$ | 3 | 1 |
| 2 | Rows and ranks reversed | $(+,+,+)$ | 2 | 2 |
| 3 | Rows and ranks reversed | $(-,-,-)$ | 3 | 1 |

For each of the ten foldable assignments the left projection is exactly $D\times D$. The left arm itself excludes words outside $D$ by restriction to each oriented clause frame. For every one of the remaining 49 pairs an explicit permutation of all 168 cells respects every hinge direction and has no alternating same-page intervals. For the other six assignments the complete total-order formula is unsatisfiable even with no constraints on readouts. Its 1,572,321 clauses were replayed against a CaDiCaL proof using the proved Lean LRAT checker. Thus none of these replacements imposes a nonempty proper relation on the two left input triples. The test fixes the caps and the four indicated cores.

Even an arbitrary deterministic recoding of the right six-bit readout cannot recover a nonconstant function of the full left input on any of the ten foldable assignments. Form a bipartite graph with left and right six-bit words as vertices and a full folding witnessing each edge. For the right word, use $[A_j<C_j]$ at the physical mirrors of columns 6, 7, 10, 19, 20 and 23, in that order. Fixed changes of port names or polarities preserve connectivity. If functions $f$ on the left and $g$ on the right must agree in every fold, their values agree along each edge and hence throughout each connected component. All 49 left states lie in one component in the explicit witness subgraph for each assignment. Additional foldings cannot separate these states. This rules out deterministic information common to the two six-bit readings on the full input domain. A reduction using extra physical restrictions or other readings would require its own analysis.

Run the [verifier](mirrored_predicates.py) from this directory with the same solver and checker used above. It generates all 16 assignments, reads the [554 folding orders](mirrored_predicate_orders.json.gz), and verifies the six exclusions.

~~~sh
python3 mirrored_predicates.py --solver /path/to/cadical --lrat-checker /path/to/check-guard-lrat
~~~

## Trying symmetric exterior caps

A different attempt puts the *same* two-frame predicate in both arms and asks only that two Boolean values agree across the midpoint. In each frame take the XOR of $[A<C]$ at its local columns 5 and 8. The desired two-bit relation is exactly $\{01,10,11\}$: either frame or both must have parity one. The geometry should allow all three words and copy both bits in every fold. This is a weaker transport requirement than copying both complete frame triples.

Use either core 0 or core 2 of the preceding table, prepend one or two columns to the arm, and join it to its horizontal mirror at the center. For each added column there are eight possible choices of the three longitudinal arrows leading into the next column. Once chosen, Maekawa parity at the two incident grid vertices uniquely determines the two transverse arrows of the added column from its neighbor. Proceeding outward therefore enumerates all locally valid such caps, giving $2(8+8^2)=144$ core/cap combinations. For each, the two locally admissible alternating center phases are exchanged by reflection of the whole grid. Reflection also exchanges the arms, preserving the question of agreement.

**No combination meets both requirements.** For 137 there is an explicit folding in which the two parity words disagree. For the other seven at least one required word is impossible even on a single capped arm, so it cannot occur in a full fold. For example, for core 0 and outward-to-inward arrow masks 110 and 011 (1 means left-to-right in the isolated left arm), the word 10 is impossible. These obstructions cover only the specified cores and cap lengths.

Run the [cap verifier](parity_cap_census.py) with the [certificate records](parity_cap_census.json.gz) alongside it. It checks the 137 full rank orders directly, reconstructs the seven 28-column exclusion formulas, and replays their LRAT proofs.

~~~sh
python3 parity_cap_census.py --solver /path/to/cadical --lrat-checker /path/to/check-guard-lrat
~~~

## A restriction on using exposed row ends

Consider a proposed adapter of width at least two whose three first-column cells are exposed on their missing longitudinal page, and whose three last-column cells are exposed on their own missing longitudinal page. Exposure means the rank of a terminal lies strictly inside no hinge interval on that page. Draw the longitudinal hinges as noncrossing semicircles in the two opposite half-planes bounded by the rank line. Ignoring transverse hinges gives three vertex-disjoint row paths. Extend each terminal by a perpendicular ray into its missing half-plane. Exposure ensures the ray meets no row hinge. Truncating the rays at a sufficiently large enclosing rectangle gives three disjoint arcs joining pairs of points on its boundary. Their endpoint pairs cannot alternate in the cyclic boundary order.

At odd width the missing pages at the two ends are opposite. The cyclic boundary order visits the two sets of ports in opposite rank directions, so the row permutations at the two ends must agree. At even width all six ends are on the same side. If the first three ranks are all below the last three (or all above), their row permutations must be reverses. Thus an adapter using separated, exposed terminal triples cannot independently choose the two permutations. This is a restriction on this means of joining folding witnesses. Foldings with unexposed row ends are outside the argument.
