# Verification of crossing layers and stable matchings

The theorem applies to a complete rotation sequence split recursively into two equal halves before and after a full middle layer. Every middle cycle must meet both halves. The sizes of the intersections can differ. Recursion stops at eight. In each interior block, the missing paths from first to last events must form a partial matching. In particular each interior block may be missing up to three partnerships. The initial and final blocks are arbitrary. At sixteen the only assumption is the split with a crossing layer.

For that class the maximum is the Irving–Leather number $I_n$. With a missing stable pair the maximum is $I_n-D_n$, where $D_8=20$ and $D_{2m}=I_mD_m$. Above the latter bound every event is a swap and the only counts are $I_n$, $I_n-7D_n/10$ and $I_n-9D_n/10$. A general strict profile need not have the prescribed decomposition. These conclusions leave the unrestricted maximum open at sixteen and above.

## Dependencies and credit

The [Irving–Leather construction](https://doi.org/10.1137/0215048) supplies the lower bound. [Jamar Johnson](https://doi.org/10.5281/zenodo.24759637) has priority for the unrestricted maximum at eight. See the [priority and verification record](prior-work.md). The [earlier project argument](recursive.md) treats recursively split full schedules.

[Tohid Atashbar, version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) proves these maxima and the three counts for swap bridges with complete reach in the interior blocks. See Theorems 42 and 196 and, for alternating cycles at sixteen, Theorem 73. Our extension allows failures of reach, at most one at each input or output, and crossing cycles of arbitrary lengths and intersection sizes. The proof counts the ideals that can omit a crossing event even when a line must finish. It also proves an inequality for separating two specified labels in the sums on ordinary trees.

The article uses Atashbar's weighted comparison (Lemma 102) and the unchanged local tests (Lemma 195). It uses the structure and spectrum of the high-count blocks and full recursive histories in Theorems 22 and 42 and Lemmas 193 and 198. The article gives the comparison proof from Lemma 194 with the scalar induction applied to all subsets. The proof of the new bound does not require resolving the unrelated open cases in the cited paper. The code for the support recurrence in [bridge-core.hpp](bridge-core.hpp) was adapted under the MIT license from the author's [gram.cpp](https://github.com/tatashbar/cost-of-a-missing-stable-pair/blob/fd49202220486f0ab53c4bd7c5f66478db7ed565/code/gram.cpp). The copyright and license are in that header.

## Replaying the proof

Use C++20 with signed 128-bit integers and Python 3.10 or later. Run in this problem directory. Leave assertions enabled. Only the external replay in the next section needs a separate repository.

~~~sh
set -eu
out=$(mktemp -d)
for p in bridge-cones bridge-audit bridge-gram bridge-direct
do
    c++ -O3 -std=c++20 -Wall -Wextra -Werror "$p.cpp" -o "$out/$p"
done
"$out/bridge-cones" "$out/vectors.dat" > "$out/bridge-cones.txt"
"$out/bridge-audit" "$out/vectors.dat" > "$out/bridge-audit.txt"
"$out/bridge-gram" > "$out/bridge-gram.txt"
"$out/bridge-direct" > "$out/bridge-direct.txt"
python3 -I bridge-check.py > "$out/bridge-check.txt"
for p in bridge-cones bridge-audit bridge-gram bridge-direct bridge-check
do
    cmp "$p.txt" "$out/$p.txt"
done
~~~

[The separation calculation](bridge-cones.cpp) builds two lists of upper bounds for genuine histories ending on opposite sides of a cut. All required small support counts are exact in a key. Larger coordinates and heights are maximized. Every removal by dominance has a replacement at no greater cost, at least the same permitted height and at least the same sorted entries. At zero cost the program admits an extra 42 possibilities for the first side, which only weakens the bound. The SHA-256 of the sorted lists is `29563b0a55995385c20648fde63330578777282306166460a37850f10435b94f`. The [result](bridge-cones.txt) bounds the total number of ideals by 236 when a connection is missing in a regular block. It gives the successive bounds 230, 226, 215 and 209 at middle costs at least 7, 11, 15 and 18.

[The separate checks](bridge-audit.cpp) recompute all 3,061,538 admitted products. For every possible latest-group pattern at widths five through eight the checker first lists raw layers by arbitrary disjoint subsets. It compares their intersection counts with those of the actions actually generated and checks all transfer formulas. At eight the 107 patterns give 265,791 choices and 27,295 orbits. On seven lines 2,500 deterministic sample words test the filter counts, costs and line heights at 22,610 successive layers against 326,673 filters. [Audit log](bridge-audit.txt). The samples test the implementation. Exhaustion for the bound uses the small-row transition proof in the paper.

[The local tests](bridge-gram.cpp) first run through all costs on five to seven lines. The maximum entries are 20, 48 and 96, with 81 on seven through cost 37. The eight-line graph has 49,265 keys. It contains all 11,794,970 accepted arcs even when more than one incoming arc gives the same small rows. A key determines the permitted layer types, so its first occurrence suffices for arc generation. A change of a predecessor vector at a later budget is passed on through those same arcs. A proper subdomain lookup may merge hash values by taking the maximum. An exact state comparison always uses the whole key.

The final test uses only the 44,008 terminal keys that have a singleton latest group, a necessary condition for a miss. The bounds for a regular block on its proper domains apply here, after the unrestricted forward calculation. The program checks every applicable range of the block count. The underlying scaled vector in the paper may have rational entries. The program uses integral upper bounds. [The completed run](bridge-gram.txt) resolves all but 21 terminal keys directly. On those 21 it needs 269 calls, with maximum depth four. The test on an upper vector is sufficient for success. A failure causes subdivision. To reuse a covering list, every member is tested under the new suffix.

[The second program](bridge-direct.cpp) uses the same incoming graph and forward tables. It takes the last arc one at a time, regenerates the destination key, and computes the Gram sums separately, including a check via column products for the weighted case. It keeps only positive and negative monotonicity tests at the current terminal key. It never removes an arc merely because its upper bound failed. [Direct log](bridge-direct.txt). The two traversals give the same 21 exceptional terminal keys. The second traversal uses 6,136,466 paths and 427 subdivisions. The call depths differ by one because the second run records calls even on paths that pass without subdivision.

[The strict preference tests](bridge-check.py) verify a block on eight men with 62 partnerships and exactly one missing path. They enumerate every permutation against both rankings and compare the stable assignments with the assignments from all ideals. The [output](bridge-check.txt) gives the rankings with labels starting at zero. In the joined example, 36 of 877 ideals finishing two specified outputs omit a bridge swap. The sample with two unbalanced crossing cycles has 26 ideals and two missed connections. In addition to the algebraic proof and the Lean certificate, this script checks 570,025 pairs of block parameters by integer substitution.

## External computation

To check the input comparison in Lemma 102, use the pinned distribution. The source is under the MIT license. Inspect it before running the executable. With a fresh working directory `$out` as above, the commands are

~~~sh
rev=fd49202220486f0ab53c4bd7c5f66478db7ed565
git clone --no-checkout https://github.com/tatashbar/cost-of-a-missing-stable-pair "$out/external"
git -C "$out/external" checkout --detach "$rev"
test "$(git -C "$out/external" rev-parse HEAD)" = "$rev"
c++ -std=c++20 -O3 "$out/external/code/split16.cpp" -o "$out/split16"
"$out/split16" > "$out/split16.out"
tail -4 "$out/split16.out"
~~~

The expected last line is `weighted bound verified`. The three endpoint comparisons have worst excess zero. Hash iteration order may affect intermediate counters across systems. See the [original output](https://github.com/tatashbar/cost-of-a-missing-stable-pair/blob/fd49202220486f0ab53c4bd7c5f66478db7ed565/results/split16.out). The cited results are used as mathematical inputs. The new checks do not independently reprove every theorem of the external paper.

## Lean 4

Use Lean 4.19.0 and mathlib v4.19.0 with the [project paths](lean/README.md). To check the modules from scratch, create a new folder as above and use the library paths without earlier project objects.

~~~sh
mkdir "$out/lean"
for f in Meeting ReachHoles CrossingReach CrossingSums BridgePrice BridgeThreshold
do
    cp "lean/$f.lean" "$out/lean/"
    (
        cd "$out/lean"
        export LEAN_PATH=".:$LEAN_PATH"
        lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
    )
done
~~~

* [ReachHoles](lean/ReachHoles.lean) follows labels through a history of permutations. It checks the two missing pairs implied by an absent connection, the row and column restrictions with three or fewer missing pairs, and a packing bound on incomparable last events.
* [CrossingReach](lean/CrossingReach.lean) proves unique missing inputs and outputs, the existence of same-side paths, and the two-event structure of a propagated failure for relations composed through a common set of middle events.
* [CrossingSums](lean/CrossingSums.lean) proves the injection on selected events and the inequality extending the two mixed sums separately. The maps from the two halves to events need only be surjective.
* [BridgePrice](lean/BridgePrice.lean) proves the two estimates for one omitted event, a payment bound, and the arithmetic induction for larger sizes.
* [BridgeThreshold](lean/BridgeThreshold.lean) proves the three quadratic comparisons for the first step over rational counts with the tabulated payments. The module does not assume the comparisons or evaluate them by native compilation.

These files built from copied sources, treating warnings as errors. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. A negative control requiring the threshold inequality at zero gain and positive cost failed. The combinatorial decomposition, the external comparisons, the computer enumeration and the resulting complete upper bound are outside this Lean verification.

## Review and authorship

Two separate fresh-context Codex reviews examined the general proof and the finite calculations. The first reconstructed the cost inequalities and the examples. It identified a gap in using scalar induction only on common unions of blocks. A selected node in one tree can cut across terminal blocks of the other. The manuscript uses all subsets for this induction and explains why every eligible variable still occurs in exactly the required number of factors. It also explains why the constructed examples admit complete rotation sequences. The second review independently recovered the small-order maxima and the counts of action orbits and checked the hypotheses of the two finite lemmas. It found a distinction between rational scaled entries and their integer upper bounds, an extra empty-word case, and three numerical conclusions that had been printed without being asserted. The exposition and assertions now cover these points. The reviewers relied on the project for the final large enumerations. These checks are not external peer review.

Nazeeh Abdul-Hadi chose the conjecture, directed the sequence of investigations through order eight and beyond, and required verification against the original preference model, current priority checks, formal work and reproducible publication files. OpenAI Codex developed the proof and computation for the extended class, wrote the programs and Lean modules, conducted the replays and drafted the manuscript. The prior results and the licensed source adaptation are identified above.
