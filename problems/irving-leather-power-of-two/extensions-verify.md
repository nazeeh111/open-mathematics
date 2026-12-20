# Verification of the bound 433,339 at order sixteen

The consolidated preprint *Stable matchings at powers of two and an upper bound at order sixteen* treats complete strict rankings on both sides. The unrestricted bound is **195,472 ≤ M(16) ≤ 433,339**. The integer 433,339 is the largest of several upper estimates. It is not an example. The proof is computer-assisted and relies on prior results. No arXiv submission or external referee report is claimed.

The [full-layer supplement](layers-verify.md) covers the equality at 195,472 for complete rotation sequences in full layers of arbitrary cycles, including complementary ranks. The [group supplement](groups-verify.md) covers all aligned blocks of eight and the generalizations concerning the orders of the groups. Neither restriction is imposed on the upper bound verified here. The [prior-work record](prior-work.md) discusses the earlier results, including [Jamar Johnson's proof at eight](https://doi.org/10.5281/zenodo.24759637).

## Reproducing the calculation

Use a clean directory for outputs, a C++17 compiler and Python 3.10 or later. Start in this problem directory. Keep assertions enabled. The two executables read exactly the same [table](extension-bounds.txt). The numbers in the output are visit counts. An early exit or a prefix of a transcript does not certify all the bounds.

~~~sh
set -eu
out=$(mktemp -d)
for name in extension-check extension-replay
do
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$name.cpp" -o "$out/$name"
    "$out/$name" < extension-bounds.txt > "$out/$name.txt"
    cmp "$name.txt" "$out/$name.txt"
done
~~~

The external inputs come from [Tohid Atashbar, *The cost of a missing stable pair*, version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). His Python modules are code. Review them before running. The [file manifest and copy routine](gates-assemble.py) restrict the inputs to a temporary tree of hash-checked files. The new scripts import the same manifest via [window-assemble.py](window-assemble.py). They use neither an LP solver nor an optimization cache. Continue in the same shell.

~~~sh
rev=fd49202220486f0ab53c4bd7c5f66478db7ed565
git clone --no-checkout https://github.com/tatashbar/cost-of-a-missing-stable-pair "$out/ata"
git -C "$out/ata" checkout --detach "$rev"
test "$(git -C "$out/ata" rev-parse HEAD)" = "$rev"
for name in window-assemble extension-assemble extension-test
do
    python3 -I -B "$name.py" "$out/ata" > "$out/$name.txt"
    cmp "$name.txt" "$out/$name.txt"
done
~~~

For the earlier inputs, the [seven-event verification](windows-verify.md) gives the two checks of the raised line bounds and the smaller rotation counts. The [full-cut record](gates-verify.md#external-evidence) gives commands for the gate tables, retained-link estimate and external computations, including the rooted enumeration. The numerical constants in the final table for the earlier cases come from those results. The new assembler checks the four new triple bounds and the eight terminal estimates. It does not run all the earlier searches.

## The local table

There are three values of the support bound $s=9-r$ for inner parameter $r=2,3,4$. A row contains $s$, a bound $R$ from 0 to 55 on the union of the inner links, then bounds for one through $s+1$ consecutive starts. The bound at zero is implicit. In a link of size $z$ on eleven couples with a line of designated length $d$, take $R=z-d$. Any shorter segment uses the same budget. There are 168 rows and 1,176 entries, all tested as upper bounds. The proposed values came from exploratory runs. Every bound is checked from scratch with no node limit or time-based acceptance criterion.

* [The first program](extension-check.cpp) extends a prefix by one link size and one adjacent intersection. The only prior table entries used for a prefix or suffix are for strictly shorter lengths. It bounds future positions by counting contributors that would have to be in both an earlier and a later link. It tests the central windows under every permitted support size until one succeeds. The [transcript](extension-check.txt) counts 7,254, 959,262 and 16,698,070 incomplete prefixes for $s=5,6,7$ respectively.
* [The replay](extension-replay.cpp) chooses cumulative arrivals and departures. It tests the price inequalities by increments and uses the maximum budget on a plateau after checking monotonicity. The independent loop order gives [448 separate budget tests](extension-replay.txt), visiting 6,101, 994,501 and 15,740,631 incomplete prefixes. Neither program reaches a complete violating word.
* The adjacency and nested inequalities use the ambient bound $w=n-2-p$ for parameter $p$. Replacing it with a measured support size is invalid. On eleven couples start at the identity, perform swaps $(1,2),(1,3),(1,4),(1,5)$ and then $(6,7),(8,9),(6,8),(7,9),(6,7),(8,9)$. The two parameter-two windows of the first man's line and their common extension all have the same six events on four couples in their links. The ambient bound on the sum uses $w=7$. The independent audit supplied this example. The code already used the ambient parameter.
* As a negative control, replacing the first bound on the line starting `5 1` with zero made both executables reach their complete-word assertions. This checks the strict comparison on a controlled violation.

## Integer multipliers

The [list](extension-prices.json) consists of pairs of a row identifier and a signed integer at scale $10^{17}$. There are 2,831 entries. All 633 negative multipliers belong to the 1,443 equalities. A negative test on a `stair` inequality failed at the sign check. The [assembler](extension-assemble.py) generates the inherited rows using Atashbar's `model(m)` at the actual event count. His individual row inequalities in the proofs of Lemmas 142 and 143 and his global reserves are inputs. The new prices were found using HiGHS. The rational sum checks them without trusting the numerical solver.

| Row names | Count | Meaning |
|---|---:|---|
| `ends`, `path` | 86, 115 | Missing extensions and the comparison at two lengths. |
| `drop`, `stair` | 73, 21 | Loss at a constant threshold or thresholds indexed by the retained size. |
| `chain` | 80 | Local table applied inside links of four-event windows. |
| `new` | 1 | The earlier seven-event estimate with link sizes raised to at least 16. |
| Other rows | 2,455 | Identifiers in Atashbar's generator. |

For `stair` the list after $b$ runs from $y=0$ to $y=\binom{14-b}{2}$. The thresholds must be nonincreasing. The comparison is valid for every realization of the selected lines. For `drop` the checker uses the complement in all directed extensions, whose count at parameter $b$ is $2W_{b+1}$. In the 119-swap case both error budgets are zero. At 120 the `long` row is absent, and it contributes zero.

The [exact transcript](extension-assemble.txt) reports the constant after substitution, the number of partitions of $240-2m$ into at most sixteen parts, the largest remaining one-index term over those partitions and the positive residual. It clears the denominator by multiplying their sum by 21. Divide the resulting numerator by $21\cdot10^{17}$ and take the floor. Combining the one-index coefficients before bounding is essential. A first implementation that bounded them separately was too weak in both swap cases and failed the target checks. The published calculation handles even the negative maximum over lengths.

| Events | Type | Incomparable triples at most | Bound after the full-cut comparison |
|---:|---|---:|---:|
| 118 | General | 28,521 | 433,072 |
| 119 | General, at most 54 steps after the binary exception | 28,548 | 433,339 |
| 119 | Swaps, 55 steps after the binary exception | 28,452 | 432,754 |
| 120 | Swaps | 28,415 | 432,867 |

At most 117 events are covered by the earlier bound 432,092. We retain that proof at 117 to avoid using a reserve with the window-start issue described in the [earlier verification](windows-verify.md#the-shortfall-estimate-at-115-through-117). For $m\ge118$ the shortest designated line has length at least eleven and the omitted cap is redundant. At 119 the cited text describes the arity-excess-two possibilities. The actual [rooted generator](https://github.com/tatashbar/cost-of-a-missing-stable-pair/blob/fd49202220486f0ab53c4bd7c5f66478db7ed565/code/sixteen/rooted/past.cpp) also includes excesses zero and one. The [rooted checker](https://github.com/tatashbar/cost-of-a-missing-stable-pair/blob/fd49202220486f0ab53c4bd7c5f66478db7ed565/code/sixteen/rooted/check.py) keeps them.

## Tests against complete strict rankings

The [test](extension-test.py) starts at the identity matching. It uses the XOR rounds of [window-test.py](window-test.py), deletes zero, one or two final swaps, or composes the last swap of the first round with the overlapping swap of the second round. It records new partners in chronological order for men and reverse order for women and appends every unvisited partner last, in label order. It verifies the absence of returns and checks both line orders give exactly the same transitive closure.

The [rank-based checker](group-profiles.py) constructs assignments using threshold optima computed from the lists. Every emitted tuple must be a distinct bijection without a blocking pair. A separate search fixes partners one by one and excludes only reuses and blocks between already assigned couples. It must recover exactly the same set. The number must also equal the number of antichains calculated from the history. The [transcript](extension-test.txt) includes the SHA-256 digest of each sorted set of assignments with one unsigned byte per zero-based partner.

| History | Rotations | Stable pairs | Stable matchings | Incomparable triples |
|---|---:|---:|---:|---:|
| Full XOR | 120 | 256 | 195,472 | 17,592 |
| One deletion | 119 | 254 | 190,112 | 17,273 |
| One three-cycle | 119 | 255 | 187,432 | 17,239 |
| Two deletions | 118 | 252 | 187,432 | 16,988 |

The last two counts agree, but the assignment digests and stable pair counts differ. Deleting one swap leaves an incomplete final layer. This accounts for the difference between 190,112 here and the 190,111 ceiling with a missing pair and a complete sequence in full layers.

For each relevant case the test evaluates all 2,831 priced forms, including every identity. On the example with a three-cycle it averages over all three choices of the designated pair, with both choices of side for each window coordinate. Here each lost longer event contributes a third to its error term and the local arity excess equals the number of three-cycles in the link. The sample counts are checks of the proof's interpretation. They do not imply a universal upper bound.

## Lean 4

Use the [project toolchain and mathlib setup](lean/README.md) at version 4.19.0. With the library path for the pinned dependencies available, run the following from this problem directory.

~~~sh
mkdir "$out/lean"
for name in GateArithmetic ChainWindows DirectedWindows DirectedFinish
do
    cp "lean/$name.lean" "$out/lean/"
    (cd "$out/lean" && LEAN_PATH=".:${LEAN_PATH:-}" lean -j1 -s 65536 -DwarningAsError=true -o "$name.olean" "$name.lean")
done
~~~

[DirectedWindows](lean/DirectedWindows.lean) proves monotonicity of the retained and lost parts on shortening a chain, the counting inequality for an arbitrary upper set, its specialization to nonincreasing thresholds, the end inequality and the union bound. [DirectedFinish](lean/DirectedFinish.lean) verifies the four integer divisions, the terminal arithmetic under the displayed input inequalities and the value in the limiting case. The compiled files have no admissions, native proof evaluation or problem-specific axioms. The dependency reports are contained in `propext`, `Classical.choice` and `Quot.sound`. As a negative control, Lean rejected the proposed inequality `charge 119 3041 28548 1583 ≤ 433338` as false.

The [earlier Lean verification](lean/README.md) includes the exact lower construction at all powers of two and a separate, weaker unrestricted exponential upper bound directly on strict profiles. The new proof at sixteen relies on the written rotation and counting arguments, external estimates and finite certificate checks. There is no end-to-end Lean proof of 433,339 or of the conjecture.

## Independent review and credit

Separate fresh-context Codex reviews covered local pruning, the signed calculation and the consolidated manuscript. The first review reproduced 962 of the first program's prefix counts and 15 complete aggregates of the second, including 346 replay cases. It checked the directed comparisons on 80 histories and identified the distinction between actual and ambient support described above. The full computations were run separately.

A second review compared all 376 additional rows and 1,443 identities, recomputed the sum with a common integer denominator and independently optimized over ordered length lists. All four numerators agreed. It checked the rooted evidence and reproduced the largest of the final bounds over 6,450 parameter cases. This review accepted the external inequalities and the table as inputs. Its in-memory calculation did not require the unused external `edge.early` routine. The published verifier uses the complete pinned dependency set. The manuscript review checked the three scopes, the table totals and the terminal arithmetic. It suggested adding the Gray code identification of the binary labels. The text now distinguishes the three-interval proof for binary group orders from the pattern proof for arbitrary orders. It also specifies that only forward vectors through layer fourteen are stored below 195,472. These project checks do not constitute external refereeing.

The lower construction and recurrence are due to [Irving and Leather](https://doi.org/10.1137/0215048). The order-eight priority belongs to [Jamar Johnson](https://doi.org/10.5281/zenodo.24759637). [Tohid Atashbar](https://doi.org/10.5281/zenodo.25362882) supplied the retained-link bound, the two-sided window method and row families, and several of the local and structural inputs. The project uses its earlier full-cut and nested-window results. Its added contributions here are the directed extension comparisons, the local bounds on eleven couples, the new combination of the inequalities and the resulting estimates. Nazeeh Abdul-Hadi chose the question, directed the work from eight couples to the unrestricted conjecture and required independent verification and publication-quality records. OpenAI Codex developed these arguments and the other two parts of the consolidated paper, implemented the checks and formal proofs, carried out the replays and drafted the text.
