# Lean verification of the quadrilateral step

[ChangingCenters.lean](ChangingCenters.lean) is self-contained. To replay with Lean 4.19.0 and its standard library, run

```sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true ChangingCenters.lean
```

The file proves a positive routing statement for the abstract five-port rule. The order around the rim is $Y_a,X_r,Y_b,X_s,Y_c$. Join the right pair of each piece to the left pair of the next, preserving the two tracks. Glue the fifth ports of the three $Y$ pieces, in order, to the first three cyclic sides of a quadrilateral. Its last side is exposed as port 4. The two left ends are ports 0 and 2 and the two right ends are ports 1 and 3.

The lower-case names `p`, `r` and `t` in the code correspond to the paper’s $P\prime$, $R\prime$ and $T\prime$. The $X$ width classes $0$, $1$ and $2$ correspond to $Z$, $A$ and $\mathcal F$.

## Reading the theorem

* `slot` proves that every listed choice with positive total width on each of $Y_a,X_r,Y_b$ and $Y_b,X_s,Y_c$ supplies the 13 routes of $W$. At total width at least two, all 19 routes of $V$ are available. The same inputs also supply route 01 outside the patterns $(L,1,L,1,L)$ and $(L,0,Q,0,L)$.
* `arbitraryWidths` states the ordinary conclusion with arbitrary natural widths. Only the lookup of the input records uses the minimum of each width and two.
* A different routing may be used for each requested output. The theorem makes no exclusion claim about the exceptional patterns or about additional routes.

## Checking the tables

A pair such as 03 denotes one path. A word such as 0213 denotes two disjoint paths, joining 0 to 2 and 1 to 3. The list `menu` assigns a bit to each matching. It includes the empty choice for a pair of optional wires. The width-zero $X$ record supplies the empty choice, 01, 23 and 0123. Width one supplies 02, 03, 12, 13 and 0123. Greater widths supply all six single pairs and the two pairings 0123 and 0213. The central square supplies the six single pairs and the two pairings 0123 and 0312.

The full five-port table is

```
01 02 03 04 12 13 14 23 24 34
0123 0213 0124 0214 0134 0413 0234 0324 1234 1324
```

The first two records are $L$, with routes 23, 24, 34, 0123, 0124, 0134, and $W$, with routes 02, 03, 04, 12, 13, 14, 0123, 0124, 0134, 0234, 0324, 1234, 1324. The remaining records omit the following routes from the full table.

| Record | Omitted routes |
| --- | --- |
| Q | 0213, 04, 14, 23 |
| P | 02, 14 |
| p | 04, 13 |
| R | 03, 14 |
| r | 04, 12 |
| S | 23 |
| T | 24 |
| t | 34 |
| V | 01 |

The product contains $11\cdot3\cdot11\cdot3\cdot11=11{,}979$ choices. The two positivity tests leave 11,914. The proof retains all eleven records at every five-port position, so every width class remains explicit.

* `replayed` checks each of 148 witnesses directly. It concatenates the paths at each of the eleven internal joints. It rejects unmatched ends and closed paths.
* `covered` computes the output tables simultaneously, using a single bit per input tuple. `locate` proves every listed tuple has the appropriate bit and `sound` extracts a valid witness from a covered bit.
* The finite proofs run in the kernel. The file prints five axiom reports. No external calculation or generated data file is needed.

The geometric construction of the pieces, the interpretation of the input records, and the other steps of the changing-centers argument remain in the article. This supplement proves the quadrilateral transfer rule only.
