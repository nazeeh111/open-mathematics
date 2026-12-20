# Checking the nested-window bound on stable matchings

For sixteen men and sixteen women with complete strict rankings the upper bound is **434,560**. The Irving–Leather example gives **195,472**. This result uses earlier computer-assisted theorems. The numerical maximum in the calculation occurs at 119 events and 54 steps between full cuts, with at least one step changing three or more swaps. That is a maximum of upper estimates. It gives no profile with this count.

## Two integer searches

Work from the directory containing this note with a C++17 compiler, Python 3.10 or later, and assertions enabled. The first two programs have no external dependency.

~~~sh
set -eu
out=$(mktemp -d)
for p in window-cost window-replay
do
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$p.cpp" -o "$out/$p"
done
"$out/window-cost" > "$out/cost"
cmp "$out/cost" window-cost.txt
"$out/window-replay" "$out/cost" > "$out/replay"
cmp "$out/replay" window-replay.txt
python3 -I window-test.py > "$out/profiles"
cmp "$out/profiles" window-test.txt
~~~

The [first enumeration](window-cost.cpp) tries one new size and then one new intersection at each depth. Each column of the lower table is recomputed on extension, including after a sibling returns. Only entries whose endpoints have been fixed are used. An entry tested at a prefix must satisfy the same conditions in every continuation. The program does not assume that all sizes are at least sixteen. It raises a size only in computing the objective. The capacity at a corner is tested before trying the possible sizes of the actual support. A capacity failure or the failure of **every** support size at one cell suffices to reject the prefix. There is no restriction on supports inherited from another cell. No hash, probabilistic test or solver result controls a branch.

The [first table](window-cost.txt) gives the number of calls at each depth from zero to the target length. The search concerns strict violations, so a prefix tying the bound even with the best possible suffix can be dropped. Proper subwords have already been bounded. At length eight for swaps, the last three depths are empty. Bounds at lengths zero, one and two are 0, 28 and 44 by hand in both cases.

The [second enumeration](window-replay.cpp) reads only the proposed thresholds from each row. It generates complete size words before choosing intersections. It sums starts minus ends to obtain link lower bounds and increments each required price until all inequalities hold. It checks all positive window lengths, with the adjacent-sum rule used only at lengths at least two. At length nine the two searches by type examine 1,754,245 and 330,084 complete size words before trying their intersections. The [output](window-replay.txt) gives separate counts of these words and nodes visited while choosing intersections. As a negative control the replay was run on a copy of the input with the general length-three bound reduced from 68 to 67. It reached its full-word assertion. This tests the relaxation used by the verifier. It need not exhibit a realizable profile.

## Checks on histories

[The Python tests](window-test.py) reconstruct two orders, one from the men's lines and one from the women's lines. They verify agreement and no returns, count incomparable pairs and triples and test each lower bound against actual links. They compute new internal, mixed and external partnerships at every stage by reading the appropriate side of each event, including past events in reverse time. Both whole lines and lines of designated events are used. The tests cover the following cases.

* The binary order-sixteen instance gives 120 swaps, 256 distinct pairs, 2,580 incomparable pairs of events and 17,592 incomparable triples. Its largest raised sum is 180.
* Deleting the last swap leaves 254 visited pairs. Combining two overlapping swaps into one three-cycle gives another 119-event example with 255 visited pairs. A Latin square obtained by trades gives 115 events with all 256 pairs visited. The test gives all four trades in order. A cyclic ordering gives fifteen events of arity sixteen.
* Two small tests explain the support qualification in the one-step bound. Starting at the identity on six couples with swaps $(1,2),(1,3),(1,4),(5,6)$, the first two and first three events of man 1 have exactly the same independent exchange in their links. Both actual supports have size two. In $x+y\le 2\binom{s-1}{2}+1$, the required bounds for the two supports are $s$ and $s-1$, so the ambient choice here is $s=3$. Using $s=2$ would fail. The tests include the five-couple version and a separate four-couple example in which one three-cycle ends two outside runs at one partnership.

See [all counts](window-test.txt). These tests supplement the proof. They do not sample profiles to estimate the maximum.

## Rational certificates and external inputs

The seven pair and triple estimates use the two-sided window inequalities of [Tohid Atashbar, version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) and the new lower bound on their payment. Continue the shell session above. The external row generators run as code. Inspect the pinned sources before executing them.

~~~sh
rev=fd49202220486f0ab53c4bd7c5f66478db7ed565
git clone --no-checkout https://github.com/tatashbar/cost-of-a-missing-stable-pair "$out/ata"
git -C "$out/ata" checkout --detach "$rev"
test "$(git -C "$out/ata" rev-parse HEAD)" = "$rev"
python3 -I window-assemble.py "$out/ata" > "$out/combined"
cmp "$out/combined" window-assemble.txt
~~~

[The verifier](window-assemble.py) imports the file manifest and upper bounds for remaining variables from [the earlier calculation](gates-assemble.py). It checks SHA-256 for all fifteen external inputs before importing from a temporary copy. It combines the original integer multipliers with the rational rows. The objective coefficient on $W_{0,0,0}$ is $10^{17}/48$. The histogram, clipping and correction rows used for the deductions are reconstructed and compared with the generator. For a given set of prices, add the fixed term, $2m$ times the rate and the positive residual. For $m<117$ also add $(117-m)$ times the correction rate. Subtract the displayed payment and any additional allowance for swaps, divide by $10^{17}$ and take the floor. The [exact values](window-assemble.txt) use rational arithmetic throughout. A separate pass checks each event count, including the cases with no full cut or with all steps binary.

The [full-cut verification](gates-verify.md#external-evidence) gives commands for checking the estimates in the cited Appendix E, including the retained-link comparison, the complete-history and rooted calculations and the two-sided rows. These replays were run on the pinned revision. The rooted program at 119 events includes total arity excess zero, one and two, despite a narrower description in the manuscript. The pair and triple maxima through 114 are recalculated from the width-eight certificates. For the treatment of exterior events and for the full-cut table use [the full-cut paper](gates/paper.pdf) and [the gate counts](gates-count.txt). The argument relies on the cited proofs, including Atashbar's bound at twelve couples. The project has not independently proved every external estimate.

### The shortfall estimate at 115 through 117

Only the reserve row $(6,0)$ is priced in `q117.json`. The cumulative shortfall calculation gives 461 up to threshold 16 and hence reserve 748 at threshold 17. The verifier checks both values. No estimate of how many windows contain a particular gap witness is required at 117. In the complete-history argument in Appendix E, the number of starts in $[l-r,l-a]\cap[1,d-r]$ is also bounded by $d-r$. For the numerical parameters $d=9,r=6,l=5,a=1$ this is three, whereas omitting that cap would give four. This observation concerns the justification of a formula. It does not establish that all those parameters occur in a history. For $m\ge118$, every designated line has $d\ge11$, and the extra cap is redundant at $r=5,6$. The test of 2,210 parameter choices is in [window-test.py](window-test.py). For $m=118$ we use the complete-history reserve. For $m=119,120$ we use the rooted estimates.

## Lean 4

Use Lean 4.19.0 and mathlib v4.19.0, with the package paths configured as in the [project instructions](lean/README.md). Build the following sources in order in an empty directory with the mathlib library path available.

~~~sh
mkdir "$out/lean"
for f in GateArithmetic ChainWindows Episodes NestedBounds WindowPrices WindowFinish WindowAcceptance
do
    cp "lean/$f.lean" "$out/lean/"
    (
        cd "$out/lean"
        export LEAN_PATH=".:$LEAN_PATH"
        lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
    )
done
~~~

* [ChainWindows](lean/ChainWindows.lean) verifies the endpoint description of a link, the ideal and filter inclusions, intersection equality and the lower table in arbitrary finite partial orders.
* [Episodes](lean/Episodes.lean) proves the line charge and aggregation bounds for a list of distinct outsider labels and the stated numbers of double charges. [NestedBounds](lean/NestedBounds.lean) proves the telescoping identity, general and swap inequalities from the specified partnership counts, the two-sided displacement estimate and propagation through the ceilings.
* [WindowPrices](lean/WindowPrices.lean) checks inequalities for **every** list of sixteen line deficits with each prescribed total. It uses potentials for the two extrema with an induction on lists and kernel evaluation of finitely many step inequalities. This includes the full integer line prices. [WindowFinish](lean/WindowFinish.lean) uses [GateArithmetic](lean/GateArithmetic.lean) to prove the seven numerical implications with denominators cleared and the final bound from the displayed inequalities.
* [WindowAcceptance](lean/WindowAcceptance.lean) applies the imported statements at specified types. It verifies that the list with two entries equal to one and fourteen entries equal to zero attains the 119-event arithmetic extremum. This does not assert that a history attains the bound. As a negative control a proposed payment one unit higher was rejected for this list.

The clean build uses no admissions or problem-specific axioms. Printed dependencies lie in `propext`, `Classical.choice` and `Quot.sound`. The full passage from a history to the charging hypotheses, the C++ enumerations, the external results and the final deduction from complete rankings are outside these modules.

## Review and contributions

Two fresh-context Codex reviews examined the window proof and the numerical application independently. The first reproduced all fourteen size-word counts, the complete counters through length four, and checked 20,206 charging stages on small histories. The support hypothesis identified in that review is explicit in the revised manuscript. The second reconstructed the priced rows, checked the shortfall estimate and counted 85 partitions of line deficits across the seven rows. Its sweep over 6,450 combinations of parameters recovered the same maximum. The shortfall dependency and the limits of the witness formula are detailed above. These were internal checks. There has been no external referee report.

Nazeeh Abdul-Hadi selected the conjecture and directed the investigation from the unrestricted eight-couple case to larger powers, including the standards for independent verification, formal proofs and publication. OpenAI Codex developed the bounds for nested links, wrote the programs and Lean modules, carried out the computations and drafted the manuscript. [Irving and Leather](https://doi.org/10.1137/0215048) gave the lower construction and the rotation representation. [Jamar Johnson](https://doi.org/10.5281/zenodo.24759637) has priority for the unrestricted order-eight bound. [Atashbar](https://doi.org/10.5281/zenodo.25362882) supplied the adjacent-window bound, the priced inequalities, the retained-link comparison and other computer-assisted ingredients detailed above.
