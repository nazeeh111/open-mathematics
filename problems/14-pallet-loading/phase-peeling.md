# Period reduction by full-column phases

Let $F(W,H;a,b)$ be the maximum number of $a\times b$ rectangles that fit into a $W\times H$ pallet. Both orientations are allowed. After dividing by $g=\gcd(a,b)$ and rounding the scaled pallet dimensions down, work with coprime positive integer tile sides $a,b$. The usual flooring argument gives an optimal packing with integer coordinates. The square case after scaling has $a=b=1$ and fills the pallet, so assume $a\ne b$. Put $p=ab$.

The following bound gives an exact period in the width for every fixed normalized height. First replace $H$ by

$$
h=\max\{i a+j b\le H:i,j\in\mathbb Z_{\ge0}\}.
$$

If $h=0$, the optimum is zero. For $h>0$ define

$$
\begin{split}
m&=\lfloor h/\min(a,b)\rfloor,\qquad k=\lfloor h/p\rfloor,\\
D&=h(\max(a,b)-1),\\
E&=(4k+1)\binom m2+4k,\\
T&=D+(D+1)p(E+1)+1.
\end{split}
$$

Then for all integer widths $W\ge T$,

$$
F(W,H;a,b)=F(W-p,H;a,b)+h.
\tag{1}
$$

The threshold is polynomial in the numerical dimensions. The proof leads to a polynomial-size certificate on any promise that bounds the normalized short pallet side by a fixed polynomial in the binary input length. It does not provide such a bound when all dimensions can be exponentially large in the input length.

## Replace the height by a fitting sum

Consider any packing into height $H$. Keep the horizontal coordinates and choose, for every pair, a separation that holds in the packing. Direct the chosen vertical separations from the lower tile to the upper tile. A directed path gives a strictly increasing chain of lower coordinates, so this directed graph has no cycles. Set each tile's new lower coordinate to the maximum sum of preceding tile heights along an incoming path, taking zero for an empty path. This preserves every chosen vertical separation. A tile's new top coordinate is the sum of the heights along some path including that tile, and is at most $H$ by the original separations. The sum is a combination of $a,b$, so it is at most $h$. The chosen horizontal separations are unchanged. Inclusion of pallets gives the other inequality, and therefore $F(W,H;a,b)=F(W,h;a,b)$ for every width.

The compaction can be computed in polynomial bit time even for unrestricted dimensions. For each $0\le i\le\lfloor H/a\rfloor$, fill the remaining height by the largest allowed multiple of $b$. The leftover height is $(H-ai)\bmod b$. To test whether any leftover is at most $d$, sum

$$
\left\lfloor\frac{H-ai}{b}\right\rfloor-\left\lfloor\frac{H-ai-d-1}{b}\right\rfloor
$$

over those indices. For $0\le d<b$ each summand is one precisely when that index qualifies and zero otherwise. Two [signed floor sums](thin.py) evaluate the count. Binary search on $d$ gives $H-h$.

Any representation $h=i a+j b$ gives a packing by stacking $i$ bands of height $a$ and $j$ of height $b$. Tiling each band from the left with the appropriate orientation leaves at most $D$ vacant unit cells for any width. A band layout of width $p$ has no vacancies and contains $h$ tiles. Consequently $F(W,h;a,b)\ge F(W-p,h;a,b)+h$ for $W\ge p$.

## What full columns preserve

A unit column with index $x$ is the strip $[x,x+1]\times[0,h]$. A full column contains no vacant unit cells. At a full column, the tiles that meet its interior partition the vertical span into an ordered list of bands. Mark a band of height $a$ by $A_r$, with $r$ the tile's left coordinate modulo its width $b$. Mark a band of height $b$ by $B_s$, with $s$ the left coordinate modulo its width $a$. The band order, phases and column index determine the incident tiles including their full horizontal spans. In particular the left coordinate is the unique integer of the indicated phase in $[x-w+1,x]$, where $w$ is the tile width.

Read the $A$ marks from bottom to top, skipping all $B$ marks, to obtain the $A$ word. Define the $B$ word by the other projection. In the $A$ word, delete any consecutive block $A_r^b$ of $b$ copies of one phase. In the $B$ word, delete $B_s^a$ in the same way. Each word has a unique reduced word. For uniqueness, two different legal first deletions either have disjoint intervals and commute, or overlap and delete the same number of copies from one run of the same letter. In the overlap case the resulting words agree. Induction on word length then gives uniqueness.

At a cut $x$ between consecutive full columns, the tiles crossing the cut persist and split the rest of the vertical span into gaps. In one gap, all tiles on the left end at $x$ and all on the right start there. All $A$ letters in the gap on either side thus have phase $r=x\bmod b$, and all $B$ letters have phase $s=x\bmod a$. The total tile height in that gap is the same on both sides. Coprimality implies that the difference of the two $A$ counts is a multiple of $b$, and the difference of the two $B$ counts is a multiple of $a$. Each gap contributes consecutive subwords in the respective projections. Reducing those subwords locally leaves identical remainders on both sides. This holds in all gaps, so uniqueness of the reduced words proves that the two reduced words are invariant along a run of full columns.

## Connecting full columns with equal reduced words

The tiles in a full column can continue indefinitely in their present vertical bands. In each band, start a new tile of the same type and phase whenever the current tile ends. This continuation provides time to schedule the following local operations.

- Two adjacent bands of different heights can exchange positions. Use the next cut where both tiles in those bands end. The two phase congruences have relatively prime moduli $a,b$, so there is a suitable cut among the next $p$ cuts. At that cut, tile the same combined vertical interval with the two bands in reverse order. All other bands can continue unchanged.
- Consecutive copies of $A_r^b$ that are also physically consecutive can be replaced by $B_s^a$, for any $s$. Both span height $p$. The cut must be congruent to $r$ modulo $b$ and to $s$ modulo $a$, so again there is a suitable cut among the next $p$. The reverse replacement uses the same two congruences.

Any prescribed interleaving of the two projected words can be reached in at most $\binom m2$ adjacent exchanges. Label the marks by rank within their type, order those labels by their destinations, and exchange neighboring inversions until the destination order is reached. Labels of a given type appear in the same order in the initial and destination lists. Each exchanged inversion therefore has different types. There are at most $m$ bands at any step.

A transfer can delete a block from its word and insert the other block at any specified position in the opposite word. First choose an interleaving that places the block to delete in one vertical interval at the required insertion position relative to the other type. The orders within each word allow this because the block is consecutive in its projected word. Realize that interleaving, then make the transfer.

For a given pair of words, let $u$ and $v$ be the numbers of deletions in their respective reductions. Each deletion removes height $p$, so $u+v\le k$. Reduce the $A$ word by transferring each of its $u$ deleted blocks to the end of $B$, always as $B_0^a$. Now reduce the original prefix of $B$ by transferring its $v$ deleted blocks to the end of the reduced $A$ word as $A_0^b$. Finally transfer those $v$ appended blocks to the end of $B$ as $B_0^a$. These $u+2v\le 2k$ transfers produce the reduced words with all $u+v$ reserve blocks of $B_0^a$ appended to $B$. The reserve count is fixed by the two reduced words and the height $h$.

For prescribed initial and final full-column configurations of equal height and equal reduced words, use the initial configuration's transfers into this pair of words, followed by the final configuration's transfers in reverse. Each transfer can be arranged by a fresh interleaving, so this argument does not depend on the schedule of cuts in the reverse sequence. Finish by interleaving the final pair of words in the prescribed order. There are at most $4k$ transfers and $4k+1$ interleavings. Each elementary operation takes at most $p$ columns, with operations scheduled at strictly increasing cuts to the right of the initial column. Thus the prescribed final configuration can be attained by the column at distance $pE$. It can then be extended to any later column by continuing the final bands with the same absolute phases. The claim uses phases specified modulo the respective widths, so a prescribed configuration at its actual column index is reconstructed with exactly its required incident tiles.

## Deleting a period from an optimum

Let $W\ge T$ and take an optimal integer packing. It has at most $D$ vacant cells and at most $D$ columns with a vacancy. Thus its full columns are divided into at most $D+1$ runs. The definition of $T$ guarantees a run of at least $p(E+1)+1$ full columns. Let $l$ and $r$ be its first and last column indices. By the invariant, the configurations at $l$ and $r$ have the same reduced words.

Keep the packing up to column $l$, shift the packing from column $r$ onward left by $p$, and reconstruct the intervening part. The endpoint configurations are now specified at $l$ and $r-p$. The shift preserves both phases because both tile widths divide $p$. The new endpoint distance is at least $pE$. The connection procedure fills all intervening columns and agrees with the tiles incident to both endpoint columns, so it splices into the fixed parts of the packing. All altered columns are full. The new pallet has width $W-p$ with the same number of vacant cells as before, so the tile count decreases by exactly $h$. This proves the other inequality in (1).

## Certificate on a polynomial height promise

If an orientation does not fit the short side of the pallet, the optimum follows by the single-orientation grid bound, or is zero. Otherwise $a,b$ are bounded by the normalized short side. Suppose this short side is at most a fixed polynomial in the total binary input length. Compute $h,T$ and remove $q$ periods from the long width, where $q$ is the least nonnegative integer with $W-qp<T$. The reduced pallet's dimensions and area are polynomial in the input length. A witness lists a core packing of $\max(0,n-qh)$ tiles, which the verifier checks by its orientations and integer coordinates. Equation (1) credits $qh$ additional tiles in the full strips. Every feasible original instance has a sufficient core packing by (1), and every accepted core plus the repeated strips yields a feasible original instance.

For unrestricted inputs $T$ and the core tile count may be exponential in the input bit length. The proof also handles a run via an explicit sequence polynomial in the numerical height, which can be exponential in the input bit length. Input-bit compression of those descriptions remains open.

## Reproduction and verification

[period.py](period.py) implements height compaction and period removal. For distinct coprime sides, `reduce_width(W,H,a,b)` returns the core width and height, the number of removed periods and the exact tile credit. [test_period.py](test_period.py) compares compaction with a direct search, checks transitions between fully tiled columns against the reduced-word classification on small heights, and compares the reduced core with the independent unrestricted frontier solver on long pallets. Run `python3 -m unittest -v test_period`.

[PhaseWords.lean](lean/PhaseWords.lean) checks the local replacement invariant for the two projected words from equal-height arithmetic and coprimality. The geometric connection, confluence of reductions, splicing bound and certificate complexity are proved in this note. No claim of priority for strip periodicity is made.
