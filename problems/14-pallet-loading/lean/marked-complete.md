# An end-to-end marked-column verifier in Lean

The [automatic sweep](marked-auto.md) recovers all tiles touching vacancy-bearing columns in a smaller equivalent packing problem. This supplement connects that result to an executable completion routine and the original real-coordinate question. It separates the existence of short observation records from the time required to finish a packing.

**The reference verifier can take exponential time.** It tries both possible orientations at the lowest, then leftmost free cell. The [polynomial tiler](../uniform-stairs.md) is proved mathematically and tested independently. Its implementation is outside this Lean proof.

## Exact statement

All names below are in `PalletLoading.Marked.Serial`. Give the verifier five positive integers $A,B,u,v,n$ and a list of bits. Each rectangle may independently take either orientation and have an arbitrary real lower-left corner. Boundaries may touch. Write

$$
g=\gcd(u,v),\qquad
K=\max\{1,\lfloor A/g\rfloor\lfloor B/g\rfloor-n(u/g)(v/g)\}.
$$

[MarkedComplete](MarkedComplete.lean), `bit_iff`, proves equivalence between feasibility and existence of an accepted word of at most `allowance A B u v n` bits. The executable predicate is `accept A B u v n code`. The theorem `bit_sound` has no word-length hypothesis.

The bound depends on the branch of [the Lean kernel](KernelRaw.lean). In an arithmetic branch the allowance is zero. On a search board write $a,b$ for its ordered tile lengths, $H$ for its height and $P=ab$.

| Case | Maximum bits | Lean result |
|---|---:|---|
| $H<3P$ | $618K^2$ | `bit_short` |
| Any case | $28\,230K^3$ | `bit_bound` |

The bound is for this one family of observation records. The [paper](../marked-lines.pdf) uses a second type of observation on tall boards to obtain a better asymptotic bound. Neither bound is polynomial in binary input length for arbitrary $K$.

## Why the verifier needs no unreported data

For the 17 by 11 example with 31 tiles, this particular reader observes just the column containing the one vacant square. It uses 354 bits at its conservative field width. Four tiles are recovered by the marked column and 27 by search. The [separate 132-bit example](marked-bits.md#a-physical-example) uses a different field width and also marks a row. It reserves twelve tiles and gives a different completion problem.

The code stores the vacancy coordinates and the [bit stream](marked-bits.md) for marking exactly the columns containing a vacancy. The marks need no separate mask. The decoder visits the columns in order and interprets each orientation bit using two projected lists of phases.

1. [MarkedAll](MarkedAll.lean), `every_search`, proves the payload bound and the recovery theorem from the original five integers. An undecided board has $\lfloor H/P\rfloor<30a$. With $a\le b\le6K$ there are fewer than $1080K^2$ tiles per column and at most $K$ marked columns. The earlier restoration count and field-width bound give the displayed cubic estimate.
2. [MarkedReserve](MarkedReserve.lean), `fixed_iff`, shows that the decoder obtains exactly the tiles touching a selected column. A tile that touches two or more selected columns is retained only once. The theorem `free_iff` identifies the unoccupied region passed to the completion routine.
3. [MarkedComplete](MarkedComplete.lean), `opened_free` and `leftover`, proves that every missing cell can reach the exterior with at most one turn and that the remaining cells have an exact tiling. The proof uses the original unreported tiles as a witness. Those tiles are absent from the code and from the inputs to the routine.
4. [MarkedFill](MarkedFill.lean), `search_complete`, proves that the reference finite search finds a completion on every tileable finite region. The first free cell forces a lower-left corner. Deleting a tile there decreases the region size. The theorem `search_sound` proves an exact tiling on any success.
5. [MarkedComplete](MarkedComplete.lean), `combine_completion`, checks the union of the recovered and newly found tiles. The independent post-check in [MarkedFinish](MarkedFinish.lean) verifies the geometric claim. Thus a bad bit stream or a bad completion cannot certify an impossible packing.

The interface theorem `with_solver` permits replacement by any routine satisfying `Works`. That contract only requires exact output on tileable finite regions satisfying the stated opening property. `finite_works` proves the contract for the actual two-orientation search, so `bit_iff` has no unproved problem-specific assumption. The contract has ordered coprime positive tile sides, including the bar case. The polynomial tiler paper treats the range $2\le a<b$. The theorem gives no polynomial running-time guarantee for the finite search.

## Replay

Use the Lean project and Python 3.10 or later. From the Lean directory, run

~~~sh
lake build MarkedComplete MarkedCompleteReplay
python3 -B ../audit_marked_complete.py
~~~

The [driver](MarkedCompleteReplay.lean) receives the source positions for a separate encoding comparison. Its actual verification calls have only the original five integers and the bit string. The [Python audit](../audit_marked_complete.py) checks the encoded fields, the recovered marked tiles and the final geometry after lifting to the original pallet dimensions. The trial set exercises arithmetic decisions, both board-height regimes, nontrivial scaling, clipped margins and malformed words.

Ten packing trials use 10,210 bits. They recover 31 fixed tiles and find 179 by finite search. On the 24 by 18 board eight fixed tiles leave 63 to find. At least one recovered packing differs from the source used to generate its bits. The test also calls the verifier directly on words without any encoder input, checks both arithmetic branches and compares the lifted coordinates at a common divisor exceeding $2^{600}$.
