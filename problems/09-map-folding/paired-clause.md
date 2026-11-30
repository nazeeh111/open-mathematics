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

## A restriction on using exposed row ends

Consider a proposed adapter of width at least two whose three first-column cells are exposed on their missing longitudinal page, and whose three last-column cells are exposed on their own missing longitudinal page. Exposure means the rank of a terminal lies strictly inside no hinge interval on that page. Draw the longitudinal hinges as noncrossing semicircles in the two opposite half-planes bounded by the rank line. Ignoring transverse hinges gives three vertex-disjoint row paths. Extend each terminal by a perpendicular ray into its missing half-plane. Exposure ensures the ray meets no row hinge. Truncating the rays at a sufficiently large enclosing rectangle gives three disjoint arcs joining pairs of points on its boundary. Their endpoint pairs cannot alternate in the cyclic boundary order.

At odd width the missing pages at the two ends are opposite. The cyclic boundary order visits the two sets of ports in opposite rank directions, so the row permutations at the two ends must agree. At even width all six ends are on the same side. If the first three ranks are all below the last three (or all above), their row permutations must be reverses. Thus an adapter using separated, exposed terminal triples cannot independently choose the two permutations. This is a restriction on this means of joining folding witnesses. Foldings with unexposed row ends are outside the argument.
