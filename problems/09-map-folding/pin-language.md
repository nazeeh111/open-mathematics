# Linear-time recognition for isolated pins

Choose a word of length $n$ over $\{0,A,C\}$ with no two consecutive nonzero letters. It specifies a fully MV-labeled three-row grid as described below. The two nonzero letters change a local pattern at one column, called a pin. Let $J$ be the set of boundaries between two consecutive zero columns.

**The grid folds if and only if all pins have the same type and $J$ is empty or a single interval of boundary indices.** The first condition holds vacuously with no pins. Recognition and construction of one valid stack take $O(n)$ time. The [implementation](pin_language.py) also identifies the family directly from the usual $5n-3$ input bits by decoding the transverse labels and checking every remaining label.

There are $(2^{n+2}-(-1)^n)/3$ distinct inputs of width $n$ in the family. Indeed, their count satisfies $T_n=T_{n-1}+2T_{n-2}$ by the last letter, with $T_0=1$ and $T_1=3$. The transverse labels identify the word uniquely. Some inputs change both seams. Every accepted input has at least one constant seam.

## Physical input and the transmitted comparison

Use zero-based columns and rows $A,B,C$. An arrow points from a lower rank to a higher rank. In the all-zero pattern the transverse arrows point **toward** $B$ at every even column and **away from** $B$ at every odd column. All longitudinal arrows point from even to odd. At an $A$-pin reverse the upper transverse arrow and the longitudinal arrows on rows $B,C$ at each incident boundary. At a $C$-pin reverse the lower transverse arrow and the longitudinal arrows on rows $A,B$ at each incident boundary. Each boundary meets at most one pin. At an interior vertex touched by a pin either zero or two incident labels change, preserving Maekawa parity. The ordinary pattern itself satisfies Maekawa parity.

These directions specify ordinary MV labels through the [checkerboard rule](README.md#the-layer-order-model). With 0 for mountain, the bit on an eastward or downward grid edge is the reversal bit of its arrow XOR the parity of its initial cell. On the two transverse seams the column labels (upper, lower) are 00, 10 and 01 for the three respective letters.

At an ordinary boundary from even column $e$ to odd column $o$, both even outer cells precede $B_e<B_o$ and both odd outer cells follow $B_o$. All three longitudinal hinge intervals span the gap between those middle cells. Their ends must be oppositely ordered to avoid a same-page crossing. Hence $A_e<C_e$ holds exactly when $C_o<A_o$ holds. Use those respective comparisons as the normalized bit on ordinary columns.

For an $A$-pin at even column $e$ and either neighboring ordinary odd column $o$ the directions give
$$
B_o<C_o<C_e<B_e<A_e<A_o .
$$
Thus the neighboring ordinary column has normalized bit one. An $A$-pin at an odd column has the rank-reversed chain with the parity roles exchanged and gives the same normalized bit at its ordinary neighbor. A $C$-pin exchanges the outer row names and forces bit zero instead. If two successive pins have different types, the one or more intervening ordinary columns must carry both bit values. This excludes every mixed word.

## Why two separated groups of ordinary joins cannot occur

By row reflection it suffices to consider $A$-pins. If the ordinary joins do not form one interval, there is a maximal segment of boundaries incident to pins, with an ordinary join at each end. Its columns alternate and its two end columns are ordinary. Suppose these ordinary columns have odd indices. The segment contains $t\ge1$ even pins. Write $O_0,\ldots,O_t$ for the transverse rank intervals $[B_o,A_o]$ at the intervening odd columns, and $P_i$ for the interval $[B_e,A_e]$ at the pin between $O_{i-1}$ and $O_i$ ($1\le i\le t$). The displayed chain puts $P_i$ strictly inside both neighbors. The $O_i$ are intervals of hinges on a common transverse page; adjacent ones overlap and must therefore strictly contain one another in one direction.

At the left ordinary even column $E$, its top cell precedes the bottom endpoint of $O_0$. If $O_1$ contained $O_0$, the ranks of the four top cells would occur in the order $A_E<A_{P_1}<A_{O_0}<A_{O_1}$, using subscripts for the corresponding columns. The longitudinal hinges $E$–$O_0$ and $P_1$–$O_1$ lie on the same page and would cross. Thus $O_0$ contains $O_1$. By reflection $O_t$ contains $O_{t-1}$. For $t=1$ these two containments already contradict one another.

For $t\ge2$, the sequence of nesting directions must change from decreasing to increasing somewhere. There is an $i$ with $O_{i-1}\supset O_i\subset O_{i+1}$. Denote the bottom endpoints of the five consecutive intervals $O_{i-1},P_i,O_i,P_{i+1},O_{i+1}$ by $X,Y,Z,W,V$. We have $X,V<Z<Y,W$. The hinges with rank ends $(X,Y)$ and $(Z,W)$ lie on the same page, so $Y<W$ is impossible. On the other longitudinal page the hinges $(Z,Y)$ and $(V,W)$ exclude $W<Y$. The ranks are distinct. If the ordinary columns of the segment have even indices, reverse the rank order and shift the parity convention by one column. This gives exactly the same inequalities, with the two longitudinal page names exchanged. Reversal preserves nonalternation. This proves necessity in both cases.

## Constructing a full fold

It suffices to treat $A$-pins and the unpinned input; exchange $A,C$ for the $C$-only case. First fold the upper two rows. In a segment whose boundaries all meet a pin, the column letters alternate. Every transverse upper-strip arrow has the same direction there: parity changes each step and so does the pin status. The $A$-row arrows go even to odd and the $B$-row arrows odd to even. If the lower-ranked row is $A$, place its even cells first; if it is $B$, place its odd cells first. List that first parity in physical order and the other parity in reverse physical order, or use the reflected choice for both. Put the other row above, in the exact reverse column order of the lower row. Each row respects its directions. Its longitudinal hinges on either page nest since their end lists are reversed. The two rows have disjoint rank ranges and all transverse intervals nest. This constructs one packet, and also handles a single column.

If $J$ is empty, one such packet is the complete upper strip. Otherwise write $J=\{l,\ldots,h-1\}$. Form a left packet from columns $0,\ldots,l$ and a right packet from $h,\ldots,n-1$. In both cases the interface column is ordinary. Its parity is the one placed first in the lower row. Choose decreasing physical order within that parity on the left, increasing on the right. This puts the interface cells at the two extreme ranks in each packet. Each interior column $l<j<h$ is an ordinary two-cell packet, ordered $A_j,B_j$ at even columns and $B_j,A_j$ at odd columns.

Treat the packets as columns $l,\ldots,h$. Place the even packets in increasing physical order and then the odd packets in decreasing order. Each join on either longitudinal page nests with other joins on that page, since increasing even endpoints correspond to decreasing odd endpoints. Its two hinges also nest because an even interface lists $A,B$ and an odd one lists $B,A$. No private interval can straddle either extreme interface rank. Transverse hinges in distinct packets have disjoint rank ranges.

Finally replace each $B_j$ by $(C_j,B_j)$ at even $j$ and by $(B_j,C_j)$ at odd $j$. The lower seam is constant, and rows $B,C$ have identical longitudinal directions. The copied hinges nest and every new transverse hinge joins consecutive ranks. This [uniform-seam extension](seam-deletion.md#extending-a-witness) supplies the complete folding. The construction uses only linear scans of the input and rank lists.

## Even-column subfamily

At width $n=2m-1$ allow choices only at even columns. Reading those $m$ letters alone, the condition becomes $A^*0^*A^*\cup C^*0^*C^*$: all zero letters, if present, must form a single interval. There are $1+m(m+1)$ accepted choices among $3^m$. For each possible pin type, choose a nonempty interval of zeros or no zeros, and count the all-zero word only once.

## Two distant exceptions

At every odd width $n\ge5$, place an $A$-pin and a $C$-pin at opposite ends with zeros everywhere else. Each seam differs from its constant MV word in exactly one position. Both ends force opposite values of the normalized bit. Every proper contiguous column submap folds: it omits at least one endpoint and agrees on its retained creases with an explicitly foldable one-pin map. The full arrow graph is acyclic. Choose an interior ordinary boundary; all its hinges point from even to odd, so a directed cycle cannot cross it. Each side is a proper submap with a valid stack.

The upper and lower two-row restrictions can even use the **same middle-row order**. To see this, use odd interface columns 1 and $n-2$ and all columns between them as blocks. Order the even blocks increasingly and then the odd blocks decreasingly. On either strip write $X$ for its outer row. A central even block is $(X_j,B_j)$ and an odd one is $(B_j,X_j)$. At an interface odd column $j$ with neighboring physical endpoint $e$, expand the block to $(B_j,B_e,X_e,X_j)$ on the strip whose outer row is pinned there, and to $(B_j,X_j,X_e,B_e)$ on the other strip. These lists give the prescribed rung and longitudinal directions. The endpoint boundary has its own private longitudinal page opposite that of the join at the interface. Its two hinges are disjoint or nested. On the joining page the interface endpoints remain in order $B_j,X_j$, and successive block joins nest as in the positive construction. Each endpoint block contributes the same subsequence $(B_j,B_e)$ on both strips. This proves that the common-middle-order test fails on these inputs at every odd width at least five.

With only the right-hand $A$-pin present, every even ordinary column satisfies $A_j<C_j<B_j$ and every odd column satisfies $B_j<C_j<A_j$. In particular $C_0$ lies strictly between $A_0$ and $B_0$ in every fold, at arbitrarily large distance from the single exception. Thus forcing regular upper-row cells next to their middle-row partners outside a bounded neighborhood of the exception can reject a foldable input.

## Replay and formal scope

From the problem folder run the following. The optional solver check compares every input through width seven in the family against the complete total-order SAT model.

~~~sh
python3 pin_language.py A000C
python3 pin_language.py A000A0A
python3 pin_language.py --check --solver /path/to/cadical
~~~

The [program](pin_language.py) also accepts an ordinary physical input via `--labels WIDTH BITS` and distinguishes out-of-family inputs. It checks every constructed positive stack through width nine and the two boundary deletions of the opposite-pin example through width 41. The [Lean file](lean/RemotePin.lean) proves the local reversal, its all-length propagation, the opposite-terminal contradiction and the nesting obstruction for an arbitrary bracketed pin run under the displayed rank and page conditions. The [physical obstruction theorem](lean/PhysicalRemotePin.lean) starts from the fully labeled assignment at each width $2m+5$ and proves it has no valid layer order or accepted rank certificate. The arbitrary-word classification and its general positive construction are the written arguments above. The later [three-row preprint](grid-hardness.pdf) proves NP-completeness for unrestricted recognition with only the crease labels supplied.
