# Reconstructing marked columns in Lean

The [marked-line paper](../marked-lines.pdf) asks how little of a packing the verifier must see. A marked column reveals the orientations of the tiles that meet it. Their positions follow from the ordered lists of starting residues. The subtle part is updating those lists without observing the tiles between marked columns.

## The main statements

All declarations below are under `PalletLoading.Marked`. The original geometric predicate `PalletLoading.RealPacks W H a b n` allows arbitrary real translations and either orientation independently for each tile. Touching boundaries are allowed.

- [MarkedColumns](MarkedColumns.lean), `from_real`, starts with a real packing, coprime lengths $0<a\le b$ and $WH=nab+K$. It constructs one integral packing that works for every selection of marked columns. For the data generated from that packing, `readRows` recovers exactly the marked profiles. `column_origins` recovers the original tile origins in each orientation. The number of vacant positions in the whole sweep is $K$.
- [MarkedVacant](MarkedVacant.lean), `vacant_column`, identifies those positions with the actual missing cells of the integral packing. `vacant_window` handles a moving interval along one line. [MarkedLayout](MarkedLayout.lean), `read_windows`, allows arbitrary movement of both ends if each selected interval contains every incident tile of the layout being swept. For a stripe this means first removing the reserved boundary tiles and working in transposed coordinates.
- [MarkedFinish](MarkedFinish.lean), `finish_sound`, permits any routine to propose a completion. The returned grid rectangles must pass the physical checks for divisibility by the corresponding tile sides, containment, pairwise separation and sufficient covered area. These checks do not list individual tiles inside a large grid. `original_sound` applies this test to the search branch of the existing [Lean waste kernel](KernelRaw.lean) and transfers acceptance to the five-input real problem. It uses the thresholds in that kernel.
- [MarkedThirtyOne](MarkedThirtyOne.lean), `stored_word`, `checked` and `optimum`, replay the two marked columns and one marked row of the 17 by 11 example. The generated integer fields and orientation bits serialize to exactly 132 bits. With four final zero bits the integer is `0x4082008200084200802008401080100800`. The reader obtains twelve tiles from the marks. Nineteen further tiles are supplied explicitly and the physical test checks all thirty-one together. The theorem proves $n$ tiles of size 2 by 3 fit exactly when $n\le31$.

## What is counted

For a full sweep let $M$ count the marked lines, $H$ bound the length of any line and $q=\lfloor H/(ab)\rfloor$. The [field proof](MarkedBudget.lean) counts at most $M\lfloor H/a\rfloor$ orientation bits. There are at most $4K$ vacancy ranks across the two projections. Each vacancy touches at most two transitions, which can force at most $2K$ extra restorations. At a restored line the two histories together use at most $q$ insertions, since each deletion spends $ab$ units along the line.

Thus the restoration fields cost at most $2(M+2K)(1+q)$ integers if $q>0$, and none if $q=0$. This sharpens the safe per-sweep count in the paper. The stored word also includes the original list of vacancy coordinates, counted separately. The typed records include the marks, support endpoints and the lengths of the vacancy lists as parameters. These are computed from the geometry in the paper.

## Reading the proof

1. [MarkedRestore](MarkedRestore.lean) compares the executable stack with the [wall-word invariant](WallWords.lean). The reverse history inserts constant runs at ranks in the current growing list. Theorems `recovery` and `restore_sound` prove exact reversal and preservation of the invariant on any successful restoration.
2. [MarkedTransition](MarkedTransition.lean) adds signed changes at equal ranks. [MarkedProfiles](MarkedProfiles.lean) proves that a persistent tile separates the old rank ranges, even if a new vacancy is strictly inside a departing tile. [MarkedCut](MarkedCut.lean) derives the height equation from the two profiles. `transition_of_coprime` proves the rule with an inverse supplied by Bézout's identity.
3. [MarkedPositions](MarkedPositions.lean) filters a single list of tile origins on both sides of a cut. The projected tiles whose phase differs from the cut agree at the same positions. [MarkedSweep](MarkedSweep.lean) verifies the look-ahead rule. A transition with a vacancy uses a restored old word. An ordinary transition may use the reduced old word.
4. [MarkedPairs](MarkedPairs.lean) skips known vacancies and consumes one orientation bit per encountered tile. `readRows_correct` proves recovery of the marked lines for both projections. [MarkedLayout](MarkedLayout.lean) establishes the required ordering by sorting the physical tile indices once and padding each gap with the exact number of vacant cells.

The typed sweep theorem proves recovery from generated records. Soundness for untrusted data comes from the separate physical post-check. The proofs do not verify the Python implementation, the general byte parser, the selection and construction of all stripe windows, the existence of a polynomial completion algorithm, or the global running time. The typed example proves equality with the stored word by encoding the generated records. A [separate bit reader](marked-bits.md) parses the stored word and supplies a general reader for the indicated sweep data.

## Replay

Build the project with Lean 4.19.0. Run these commands from the Lean directory.

~~~sh
lake build MarkedExamples MarkedThirtyOne MarkedReplay
python3 -B ../audit_marked_lean.py
~~~

[MarkedExamples](MarkedExamples.lean) and [MarkedThirtyOne](MarkedThirtyOne.lean) report dependencies. Their reported axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. The [audit](../audit_marked_lean.py) compares the [Lean driver](MarkedReplay.lean) against geometric data and the public Python implementation. It checks 6,143 rows, including 173 physical layouts, 377 record sweeps, 1,800 cuts, 3,413 word reductions, 95 nested histories and 285 invalid restorations. The physical checks use 31 stripe sweeps, both axis orders and two families with parameters as large as $2^{1200}$. These are finite comparisons.
