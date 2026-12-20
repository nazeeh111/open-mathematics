# Verification of the width bound

For a word of cyclic exchanges with no return to a former partner, put the events on each man's line in chronological order and take the transitive closure. Let $v_j$ be the number of antichains of size $j$, $w$ the maximum such size and $J$ the number of ideals. On $n$ couples, width at most $n/5$ implies $J\le(1+n/5)(57/25)^{n+5}$. At powers $n=2^h\ge4$ the stronger finite comparison gives $4J<a_h$. This excludes such a word for every profile with at least $a_h/4$ stable matchings. Extra precedences in a rotation order can reduce its width. The width test is for the order just defined.

The [preprint by Tohid Atashbar](https://doi.org/10.5281/zenodo.25362882), version 1.7, proves a strict loss from the binary example at width at most $n/6$. It introduces the two markings used to bound antichain ratios and a weighted calculation for chains at sixteen. Our proportional threshold uses selective support counting, two adjacent support sizes and two directions on the same chain. At sixteen this threshold only excludes widths through three. Atashbar has the more useful fixed-order estimates, including 189,900 at width at most five.

## Replay of both chain calculations

Run from this directory with C++17, assertions enabled and Python 3.10 or later. No solver or external data is required.

~~~sh
set -eu
out=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror chain-width.cpp -o "$out/main"
c++ -std=c++17 -O3 -Wall -Wextra -Werror chain-audit.cpp -o "$out/second"
"$out/main" > "$out/main.txt"
"$out/main" --whole > "$out/whole.txt"
cmp "$out/main.txt" "$out/whole.txt"
cmp "$out/main.txt" chain-width.txt
"$out/second" > "$out/second.txt"
cmp "$out/second.txt" chain-audit.txt
for test in width-pair width-rates
do
    python3 -I "$test.py" > "$out/$test.txt"
    cmp "$out/$test.txt" "$test.txt"
done
~~~

The [first program](chain-width.cpp) tracks actual women and the partners each man has already had. A marked event costs the number of men in its support when counted in a prefix ending at that event. The reward at threshold $q$ is $q$ minus this cost. The proof explains why nested pasts can be run successively. Only terms with positive reward are needed for the one-direction search, so at most $q-1$ men are active. This is a bound on positive terms in a search, not permission to discard negative terms in the two-direction argument.

* Each cycle starts at its least label. Previously unused labels take the next available names in order. Every other ordering of the first appearances can be carried to one of these by permuting the initial couples. The search includes cycles of every possible length.
* For each completed prefix the program stores the best chain score at the last event on each man's line. Positive rewards justify filling gaps by covers. The upper bound for all additional reward comes from the cost caps, pairing adjacent support sizes starting at the largest. Partial cycles are discarded only if every possible final size already fails the score test using the least possible new cost. The second run disables this last test. All lines of the two outputs agreed, including the recorded traces.
* The [separate program](chain-audit.cpp) represents unused partners by the men currently holding them, follows a cycle in the opposite direction, looks through the whole sequence of previous intersecting events, and optimizes the simultaneous size inequalities by integer dynamic programming. The results in [its log](chain-audit.txt) agree with [the first log](chain-width.txt). The implementations share the mathematical reduction and the convention for naming participants.

| Threshold | Target | Visited prefixes | Upper bound in one direction |
|---:|---:|---:|---:|
| 7 | 28 | 4,604 | 27 |
| 8 | 43 | 6,657,970 | 44 |
| 9 | 68 | 1,417,120 | 67 |
| 10 | 99 | 2,099,522 | 98 |

At eight the target is deliberately low. A score of at least 43 occurs in 712 terminal words. They give 728 marked sequences and 364 signatures up to renaming. Recomputing the score using only the marked events can overestimate it. This leaves twelve candidates for score 44, or six up to renaming. For an alleged sum of at least 87 from the two directions the proof restricts to a convex interval using at most eight men and bounds the combined length. [width-pair.py](width-pair.py) compares the occurrence patterns of all seven labels on the overlap, including any unused labels. Its [output](width-pair.txt) gives 51,728 comparisons and zero matches. The independent C++ version uses rolling bit patterns. Overlap lengths range from 7 to 20. These tests rule out the alleged sum, giving an average of at most 43. The estimate at eleven follows from nine and the adjacent-size inequality.

[width-rates.py](width-rates.py) checks the crossings of the rational functions and encloses the logarithms by the positive series for twice the inverse hyperbolic tangent, with a geometric upper bound on the tail. It also propagates integer upper bounds, rounding down at every step, through $h=18$. It verifies the lower exponential estimate at $h=16$ and the binomial comparison at $h=19$. The proof in the manuscript then applies to every remaining power. The [log](width-rates.txt) uses parts per million rounded up for reporting only.

## Lean 4

The following checks use the [pinned project](lean/README.md) with Lean 4.19.0 and mathlib v4.19.0. Run with the dependencies installed. The build order includes all local imports.

~~~sh
set -eu
cd lean
for f in SmallCases RankSlots RankCode IntervalBudget AntichainBudget \
    Meeting PrefixCounts PrefixReach ChosenMeetings WidthAverage WidthLinks \
    MarkedGrid WidthMass Subword WidthRatio RankRatio ProfileUpper
do
    lake env lean -DwarningAsError=true -s 65536 -o "$f.olean" "$f.lean"
done
~~~

* [ChosenMeetings](lean/ChosenMeetings.lean) retains the initial pairs and any selection of later pairs, taking the support in the original permutation sequence. The theorem also permits the two rank cutoffs at a meeting to differ by one. [WidthAverage](lean/WidthAverage.lean) and [MarkedGrid](lean/MarkedGrid.lean) prove both counting identities for the selected pairs, Cauchy–Schwarz on the active lines, and the numerical aggregation lemmas.
* [WidthMass](lean/WidthMass.lean) chooses two distinct new pairs at every exchange, proves there is no double counting and bounds the recursively defined supports by the pasts in the event order. [Subword](lean/Subword.lean) constructs a permutation sequence on the starting labels of each convex block and proves that partners cannot recur.
* [WidthLinks](lean/WidthLinks.lean) formalizes the incidence identity for a marked antichain and the disjointness of the corresponding sets of participants. [WidthRatio](lean/WidthRatio.lean) constructs a chronology, applies the block theorem in each link and derives the first ratio for an abstract word with line data.
* [RankRatio](lean/RankRatio.lean) builds those data from a complete strict profile, using the reverse-inclusion order of the nontrivial upper cuts in the lists of stable assignments. It proves the first ratio and the upper bound by the sum of the antichain counts for this order. [ProfileUpper](lean/ProfileUpper.lean) combines the inequalities with Pascal's identity and the binomial theorem. Its theorem `IrvingLeather.RankHistory.strict_upper` states that the unrestricted maximum is at most $(581/200)^n$ for every natural number $n$. The proof needs no hypothesis about the number or order of rotations.

The last bound, 2.905ⁿ, is weaker numerically than [Atashbar's 2.475842407ⁿ](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). The Lean proof is independent of the external bound and the computer searches. The reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. No admissions, native proof evaluation or problem-specific axioms occur. The two-direction chain search, the estimate for the second ratio in the specific event order and the sharp comparison at width $n/5$ remain outside the end-to-end verification.

## Review and credit

A fresh-context Codex reviewer checked the argument, independently enumerated 1,859 words and 1,491,097 choices of marked pairs on four couples, reproduced the search at threshold seven without partial-cycle rejection and verified the overlap counts, all seventeen finite bounds and the two tail comparisons. The review identified a Python input check that admitted a negative mask. All original masks are positive. The corrected check rejects the mutated final mask on line 74 and the original file still reproduces the counts. The reviewer did not run the larger searches or verify the Lean files. A second fresh-context reviewer examined the later unrestricted corollary and all seventeen Lean sources. Separate calculations on the 46,674 complete strict profiles of positive orders through three and two examples on four couples checked the injection, transfers, support bound in links and first ratio. The reviewer checked the rational inequalities and rounding through order 128. All seventeen modules also passed a clean rebuild with warnings treated as errors, using only the installed library cache. These are project checks, with no external referee report.

Nazeeh Abdul-Hadi chose the problem, directed the eight-couple investigation and its continuation to larger powers, and specified the verification, review and publication standards. OpenAI Codex developed the selective support argument and two-direction estimates, wrote the code, formalizations and draft, and ran the checks. The [earlier support argument](prefixes/paper.pdf) supplies the meeting method. The [prior-work record](prior-work.md) documents the published construction, the earlier proof of the eight-couple maximum and the search for previous resolutions.
