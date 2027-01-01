# Exponentially many minimal forbidden column patterns at one width

Call a fully labeled grid *minimal* here if it has no static flat fold and every proper contiguous full-height subgrid has one. For every $m\ge1$, there are at least $\binom{m}{\lfloor m/2\rfloor}$ distinct such $3\times(2m+4)$ grids. They satisfy Maekawa's local rule at every interior vertex and have a uniform lower horizontal seam.

Thus an exact list of literal forbidden contiguous column patterns for widths through $n=2m+4$ needs at least $\binom{m}{\lfloor m/2\rfloor}$ entries. Each constructed input must itself occur on the list: every proper factor also occurs as a foldable input. Even identifying patterns under grid symmetries and reversal of all labels changes the bound only by a constant factor. The proof concerns listing literal factors; an algorithm can test a succinct condition instead. The uniform-seam subclass itself has a polynomial recognizer.

## Construction in two rows

Use Morgan's two-row Justin encoding with the initial horizontal crease fixed to valley. Each internal vertex is encoded by the unique compass direction of its minority crease. In the ray diagram an E turn goes down, a W turn goes up, and an N or S marker on an upper run must match the same type wherever its downward ray meets lower paper. A segment between successive markers, counting turns and free endpoints as boundaries, is *constrained* if all of it lies above lower paper. The visible lower markers strictly within a constrained segment must contain equal numbers of Ns and Ss. The specific ENWS example described as nonfoldable in the thesis admits a [verified physical stack](lean/ENWS.lean). See [Proposition 1.4 and the ray coordinates in the earlier interval paper](https://github.com/nazeeh111/open-mathematics/blob/89cedcaa7db3d226a13aa961950437c2499d49ae/problems/09-map-folding/two-rows.pdf) for the distinction between that example and the general criterion. The construction below uses a different family. [Morgan, *Map Folding*, §§1.1 and 2.2, especially Figs. 2-8 and 2-9](https://erikdemaine.org/theses/tmorgan.pdf#page=18)

Take any length-$m$ word $w$ on N and S whose signed height never exceeds zero, with N contributing $+1$ and S contributing $-1$. Its first letter is S. Let $u$ replace that first S by N and set $v=\operatorname{rev}(w)$. Use the word

$$
u\;E\;v\;W\;N .
$$

It has $2m+3$ vertices and $2m+4$ columns. The three horizontal runs in its ray diagram go right to E, left to W, and right to the free endpoint. Denote the turn coordinates by $e>w_0$, where $w_0$ is the horizontal coordinate of W. The middle run is below both outer runs. Its markers from E to W spell $v$, and from W to E they spell $w$.

**Why the full word fails.** If the last run is above the first, the W join would intersect the first if its starting coordinate were at or left of $w_0$. Thus the first run is entirely over the middle run, with nothing between. All $m$ initial markers must match in order all $m$ middle markers. This requires $\operatorname{rev}(u)=v$, which fails at the flipped letter. If the outer runs have the same height, they must be disjoint; the first starts strictly to the right of the last run's endpoint and the same matching argument applies.

If the last run is below the first, the E join forces the last run to end strictly before $e$. It therefore lies entirely over the middle run with no intervening paper. Its sole N must match a middle N. From W to that N, the last run is constrained, and the earlier visible middle letters must balance. A matching N would therefore immediately follow a prefix of $w$ of height zero. That N would raise the height to one, which the choice of $w$ excludes.

**Why both end deletions fold.** Deleting the rightmost column drops the final N. Put all the first run's markers strictly left of $w_0$. Place the last run below the first and end it between W and the nearest middle marker. Its only segment sees no interior marker. The first run's segment reaching E overhangs the middle run on the left, so it is unconstrained. Its markers have no lower paper underneath.

Deleting the leftmost column drops the initial N in $u$. This step preserves the initial seam label because N and S vertices leave that seam unchanged. From E towards W the remaining first-run markers now exactly match the first $m-1$ middle markers. Align them and put the free start just beyond the last match towards W, strictly before the unused marker is reached. For $m=1$, place the start in the gap between E and the first middle marker. Place the last run above the first and its sole N strictly past E, so its segment from W overhangs on the right. The constrained first-run segments have no skipped markers, and the final N is free. Both described diagrams have simple centerlines and obey all ray tests.

## Lifting and counting

Append a third row with a uniform mountain seam and with its along-row labels complementary to those of the old outer row. The boundary padding lemma preserves foldability in both directions by restricting stacks and by inserting each new cell next to its old partner. It commutes with restricting to any consecutive columns. Consequently both end deletions of the three-row grid fold while the full grid fails. Every proper contiguous factor is inside at least one of these two foldable maps and inherits a fold by restriction. Each Justin vertex locally satisfies the odd minority rule, and the complementary row labels and uniform seam preserve that rule at the new row of vertices. [Padding proof](hardness.md#adding-an-outer-row-preserves-the-answer)

The original two-row labels recover the unique minority direction at each vertex, so distinct $w$ give distinct labeled grids. To count $w$, fix the number $j\le\lfloor m/2\rfloor$ of N steps. Of the $\binom mj$ walks, exactly $\binom m{j-1}$ reach height one: reflect the prefix through its first hit of one, converting one net N into one net S. The inverse reflects through the first hit of minus one, which exists because a walk with $j-1$ Ns ends at height at most minus two. With $\binom m{-1}=0$, subtraction and telescoping over $j$ give the claimed binomial coefficient. In particular the family size is at least $2^m/(m+1)$.

## Deleting an interior pair of uniform column boundaries

Deleting two columns in the interior changes the hinges. Heredity under *contiguous* restriction does not justify this operation. Here is a foldable width-five assignment, with 0 for mountain and 1 for valley. List the along-row words for $A,B,C$, then the transverse words between $A,B$ and between $B,C$:

~~~text
1100 | 1101 | 0101 | 01011 | 11010
~~~

The boundaries between columns 1 and 2 and between 2 and 3 (zero-based) have three valleys and three mountains respectively. The boundaries flanking this pair are nonuniform. A witness in zero-based row-major IDs is

~~~text
1 0 5 2 10 11 12 13 14 9 4 3 8 7 6
~~~

Delete columns 2 and 3, keep columns 0, 1 and 4, and give the new boundary between the latter two the old labels from columns 3 and 4. The reduced assignment is `10 | 11 | 01 | 011 | 110`. Its directed hinges force the cycle $A_0<B_0<C_0<C_1<C_2<B_2<A_2<A_1<A_0$. Thus contracting even a maximal interior pair of opposite uniform boundaries by this rule can change the answer.

## Reproduction

Run `python3 minimal_factors.py --word SNS` to emit an example with its complete MV bit string. With CaDiCaL available, run `python3 minimal_factors.py --check /path/to/cadical --through 5`. The checker tests infeasibility of each full grid by the independent static layer-order SAT encoding, extracts each one-column deletion directly from the labels, and tests both for feasibility. [Generator and finite checks](minimal_factors.py) · [SAT encoding](equality_stream.py)

Lean checks the zero-height walk obstruction, the mismatch after reversal and abstract list facts for recovering seeds and extracting minimal failing prefixes. The ray-diagram case analysis, the three-row construction, and the counting proof are written arguments. The later [three-row preprint](grid-hardness.pdf) proves NP-completeness for unrestricted recognition with only the crease labels supplied. [Lean lemmas](lean/MinimalFactors.lean)
