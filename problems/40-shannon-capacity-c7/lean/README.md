# A Lean 4 certificate for the seven-cycle

The [public statements](Acceptance.lean) and [independently stated coefficients](Layer.lean) certify

```math
\Theta(C_7)>3.258844060341716166798882686746053264.
```

The [audit](acceptance-audit.json) covers all 444 project modules and 45 axiom checks. The numerical comparisons include 18 independently replayed public counts, including the integer in the Kawane ledger entry, the earlier local codes, 12 side codes, the direct 350-letter code and the recursive family. The bound is the lower endpoint of an interval of width $10^{-36}$ for the positive root of a polynomial.

## Matching certificate

The [four-phase construction](../matching/mixture.tex) gives the written bound $\Theta(C_7)>3.258852129545237$. Its [Lean replay](mixture-audit.json) proves 915 closed arithmetic statements from the retained table with no axiom dependencies, and 25 further statements through the specified length under local and counting hypotheses. [FourPhases.lean](FourPhases.lean) proves the counting rule, rounding, and the exact support and entry floors of the four-event matrix. The [coverage and commands](Matching.md#four-phases) distinguish these results from the unconditional bound above.

The [additional checks](Matching.md) cover 36 balance equations and all gain floors from weighted tables. The [first two-sided schedule](both-audit.json) at $3.258851288707$ has 392 closed theorems, including 21 comparisons with individual finite powers. The [preceding schedule](matching-audit.json) at $3.258850451860$ has 333. The [revised schedule](tuned-audit.json) at $3.258851323302$ has 358. The [internal codes](inner-audit.json) at $3.258851873685$ have 356. The [last schedule of Theorem 8.1](prices-audit.json) at $3.258852000221$ has 356. The [last schedule of Theorem 9.1](products-audit.json) at $3.258852020451$ has 350. The [last schedule of Theorem 10.1](rebalance-audit.json) at $3.258852122977$ also has 350. The [new lists](revised-audit.json) and [additional offers](offers-audit.json) of Theorem 10.3 give 350 and 354, respectively, with final threshold $3.258852124626$. All these kernel replays report no axiom dependencies. The starting data are the weighted per-signature sums. Separately, [Contacts.lean](Contacts.lean) and the [generated declarations](products-contacts.json) establish separation and role counts for the local product tables, using only standard Lean axioms. [Coupled.lean](Coupled.lean) proves the rule for a joint word with two distinguished entries under common placement. [Alignment.lean](Alignment.lean) proves the delayed comparison argument assuming local rules for the rows and the schedule. [Pool.lean](Pool.lean) proves the exact matching probability for a pool and [Multinomial.lean](Multinomial.lean) proves the cancellation and type estimates. [BatchTable.lean](BatchTable.lean) proves the interior batch inequality from the weighted row sums, with [concrete replays](Matching.md#an-interior-batch-at-the-certified-prices) for both tables of Theorem 10.1 and both of Theorem 10.3. [A second loss estimate](Matching.md#leaves-spare-places-and-the-average-over-schedules) proves enough gain from the aggregate count, and [Across.lean](Across.lean) carries that implication through to a code of the stated size. [Realization.lean](Realization.lean) gives the exact-length code under the routing, readout, local and weight hypotheses. The paper combines the counting steps and verifies the hypotheses.

[The Section 11 estimates](Matching.md#copy-counts-and-integer-products-for-up-to-63-pools) allow a further division of the pools. [Ledger.lean](Ledger.lean) combines integer estimates for interior and leaf batches. [Depth.lean](Depth.lean) bounds the total charges and length from per-level data and gives the exact code conditional on the geometric, routing, table and counting hypotheses. [ExposureTree.lean](ExposureTree.lean) and [PathCount.lean](PathCount.lean) derive the raw average inequality from local estimates, the distinctness and validity of terminal outcomes and a grouping of the factors. These results have passed kernel replay. The full numerical construction in Section 11 has a written proof and three executable checks.

The [retained table for Theorem 11.6](shared-audit.json) gives 840 arithmetic statements without axiom dependencies and 25 further checks through the specified length. The [coverage and replay instructions](Matching.md#from-a-retained-table-to-the-specified-length) give the remaining geometric and counting hypotheses. [WeightedPhase.lean](WeightedPhase.lean) proves the finite mixture identity and an example with unequal phase probabilities.

## Entropy estimates

[Holder.lean](Holder.lean), [Interpolation.lean](Interpolation.lean) and [Renyi.lean](Renyi.lean) verify finite inequalities with positive rational exponents cleared. The [replay commands and scope](../energy/) distinguish the algebraic statements from the asymptotic entropy criterion. Its hypothesis remains open for the seven-cycle.

## Coverage

- [Checkpoint.lean](Checkpoint.lean) is the independently pinned intermediate result. It uses [the smaller code](../data/checkpoint.json.gz) and [its exact report](../data/checkpoint.json), with rate strictly above $3.258840779684074841572139967079$. All 107 modules compiled and passed separate kernel replay. The eleven axiom checks passed. See the [audit](compact-audit.json).
- [Upper.lean](Upper.lean) passed its standalone build and replay in all dimensions.
- [Placement.lean](Placement.lean) proves the 32-version result above $3.258840853818474285442441601139$. All 356 modules passed kernel replay and the thirteen audited declarations use only the standard principles listed below. See the [audit](placement-audit.json).
- [Acceptance.lean](Acceptance.lean) instantiates all twelve numerical side codes, four directed comparisons and the 39-version dictionary. It includes the 413-product direct code, the coefficients of three fixed recurrences, three explicit large finite witnesses and the classical all-powers theorem.

## Check the proof

Use Python 3.11 or newer and the Lean distribution pinned by [lean-toolchain](lean-toolchain), including its kernel replay tool. The proof uses the standard library only. Run in this directory.

```sh
python3 -B build.py --compact --replay
python3 -B build.py --placement --replay
python3 -B build.py --replay
python3 -B audit.py ../.work/lean
```

The first two commands select the intermediate results in `../.work/lean-compact` and `../.work/lean-placement`. The third checks the strongest target. The fourth validates the pins, dependency hashes, object hashes, kernel replay logs and axiom lists.

The default build directory is `../.work/lean`. For a fresh run pass `--out` with a new empty directory. Rerun the same command to resume. The build checks the toolchain, regenerates the proof sources, checks for unsupported declarations and compiles in dependency order with warnings treated as errors. It records hashes of the Lean sources, dependencies and compiled modules in the build directory. It audits 45 statements for the largest target, thirteen for the placement and eleven for the checkpoint with `#print axioms`. The allowed dependencies are the standard Lean principles of propositional extensionality, choice and quotient soundness. With `--replay`, the checker replays each project module in a separate process with its imports loaded. A successful build writes `proof-report.json` in that directory.

For just the all-powers upper comparison, no numerical witness is needed.

```sh
python3 -B build.py --upper-only --out ../.work/ceiling --replay
```

To check the expression independently of the large numerical files, run `python3 -B build.py --assembly-only --replay`. This gives a conditional result with the side-code statements and counts as hypotheses.

The numerical checks take considerably longer than the standalone Python verification. For example, `--through Book7` stops after a partial build. Omit that option to reach the public theorems. The option `--books 6 7` checks just those two side codes and their dependencies. With that option, `--side-data PATH` selects an alternate side-code file. Neither partial run checks the endpoint. Use `--jobs 4` when sufficient memory is available to process independent proof files concurrently. The generated sources and logs remain in the chosen build directory. Rebuild in a fresh directory when the previous cache is untrusted.

## What is proved

- [Capacity.lean](Capacity.lean) defines a code by a function from $m$ messages to $d$ letters in $\{0,\ldots,6\}$. Every two different messages must admit an output coordinate with difference $2$, $3$, $4$ or $5$ modulo seven. This implies injectivity.
- [Maximum.lean](Maximum.lean) bounds $m$ by $7^d$ using base-seven numerals and the finite pigeonhole principle. It proves that each maximum $\alpha(d)$ exists and is attained. `C7.lower_iff` identifies the existential definition of a strict lower bound $a/b$ with $b>0$ and the existence of a positive $d$ satisfying $a^d<\alpha(d) b^d$.
- `C7.seven_cycle_code` and `C7.alpha_700` give a code of size $M$ and $M\le\alpha(700)$. `C7.exact_bracket` gives $a^{700}<10^{21000}M<(a+1)^{700}$. `C7.strict_comparison` compares with the integer $K$ of cycle 23 and `C7.strict_chain` also checks the intermediate count $M_0$. For `Acceptance`, `C7.last_comparison`, `C7.improved`, `C7.wider_books` and `C7.price_step` add the published whole-component count, Du’s count and the 25-, 32- and initial 39-version counts to the comparisons.
- `C7.capacity_lower` and `C7.capacity_cut` give the strict lower bound in the two equivalent formulations. For nonnegative rationals, comparison with the real supremum is exactly this cut. Indeed a number is strictly below a supremum precisely when some member is greater, and raising both sides of a nonnegative comparison to a positive integer power preserves strict order.

## Template proof

- [Templates.lean](Templates.lean) uses a list of optional five-letter blocks. Distinct templates separate at a position fixed in both. [Histogram.lean](Histogram.lean) counts templates by number of holes via an arbitrary test function. Products convolve the coefficient lists.
- [Dual.lean](Dual.lean) carries a filled code and a template family. A union requires separation of both versions. [paired.py](paired.py) generates typed products, unions, comparisons and local arithmetic proofs. `T.direct_tally` and `T.sizes` hold conditionally on the side inputs. `Endpoint` supplies the checked inputs. This yields `C7.short_code` and `C7.template_family` without residual hypotheses.
- [Reuse.lean](Reuse.lean) proves separation and the exact population for all lengths. A continuation is consumed in order at the holes, then appended. Distinct templates retain a fixed witness, and equal templates embed every position of their continuations in the same place.
- [Growth.lean](Growth.lean) proves the integer induction used at $10^{33}$ coordinates. [Renewal.lean](Renewal.lean) and [Layer.lean](Layer.lean) express the comparison without asking the elaborator to expand that enormous power. `C7.explicit_comparison` compares the resulting population with the direct code by cross powers. `C7.capacity_from_templates` gives a finite witness for every positive rational below the root. `C7.root_interval` certifies signs at both 36-place endpoints. `C7.recursive_lower` gives the first recurrence bound.
- [Expose.lean](Expose.lean) exposes products and unions within tokens. [Envelope.lean](Envelope.lean) bounds every finite length of one recurrence by an upper ratio. [Interior.lean](Interior.lean) and [Forest.lean](Forest.lean) give the numerical statements. In [Acceptance.lean](Acceptance.lean), `C7.refined_family` and `C7.forest_family` supply the new families. The cut theorems cover every positive rational below their respective roots. The two finite theorems compare the new codes at $10^{33}$ letters with the preceding roots. `C7.forest_lower` gives the displayed bound.
- The optimized $Y_{140}$ and $Y_{8400}$ use a finite choice of family at each length. These are proved in the paper and checked in both directions by [finite.py](../finite.py) and [audit/recurrence.py](../audit/recurrence.py). The Lean proofs of the three fixed recurrences start with powers of the five-letter code. The restricted converses by clique covers and the maximization over recurrences are proved in the paper.

## Proof structure

[Words.lean](Words.lean) proves the product and union rules, and converts a valid list into a message encoder. [Masks.lean](Masks.lean) and [Physical.lean](Physical.lean) relate base-seven words to bit sets, their closed neighborhoods and tests of physical separation. [Parity.lean](Parity.lean) proves the concatenation rule for possible parities and the counting identities. [Rows.lean](Rows.lean) and [Certificates.lean](Certificates.lean) justify the column masks, row isolation and checked sums.

[The numerical generator](generate.py) emits proofs for the concrete letters. It groups the ten-letter code by identical fibres and applies the specified signed permutation to the longer inputs before encoding their points. The arithmetic uses kernel reduction. For large columns [Thin.lean](Thin.lean) allows overestimates of the possible contacts. The auxiliary [lists of omissions](omissions.json.gz) specify which label pairs to prove separated in each column. The kernel checks disjoint position masks, every listed separation, coverage by the omitted labels and the final intersection of all column masks. The lists are optional. If absent the generator checks the full pair tables. The packed tables are witnesses to the Lean checks. Incorrect numerical witnesses cannot by themselves prove the final type.

[The assembly generator](compose.py) shares repeated subexpressions of the 22,001 products. [Marks.lean](Marks.lean), [Pieces.lean](Pieces.lean) and [Weights.lean](Weights.lean) support a proof of separation for the assembly and a separate calculation of its population. The proof is first made conditional on twelve independently specified side codes at the strongest endpoint, ten for `Placement` and eight for `Checkpoint`. The alternative codes of the same width have distinct names. The inside and outside parts of the same numerical code separate automatically. [Opposite.lean](Opposite.lean) proves separation of the two ordinary parities independently of the bracketing of the products.

For widths three and four [Direction.lean](Direction.lean) tests each pair of rows for a separating column or preservation of the unambiguous parities in every column. For widths five and six [Cover.lean](Cover.lean) uses explicit row inclusions in one original product or in the ordinary power. The [generator](extend.py) supplies index maps. The kernel checks the inclusions and proves that the original outside part and the alternative inside part separate. `Endpoint` supplies all numerical inputs, their counts and the directed comparisons to the conditional result.

[Extra omission lists](extra-omissions.json.gz) provide additional hints for numerical columns. To regenerate a set of hints, compile `omit.cpp` with C++20 and run `python3 -B omit.py PATH_TO_EXECUTABLE ../data/code.json.gz OUTPUT.json.gz 5,alt 6,alt` from this directory. Omitting the hints is slower. Invalid hints cannot establish the Lean statement.

## All powers

[Positive.lean](Positive.lean) proves closure under restriction and entrywise products for matrices represented by sums of rank-one squares with nonnegative weights and positive denominators. [CycleKernel.lean](CycleKernel.lean) gives such a representation for the centered seven-cycle matrix in the last section of the paper. [Upper.lean](Upper.lean) takes products and restricts the result to an arbitrary independent set.

For integers $a,b$ with $b>0$, $3b<a\le 7b$ and $a^3+7ba^2-49b^2a+49b^3\ge0$, `C7.Lovasz.all_powers` proves $\alpha(d)b^d\le a^d$ for every $d$. The statements `upper_bracket` and `ceiling` in the same namespace certify the polynomial signs and the upper comparison with denominator $10^{36}$.

## Scope

The proof concerns existence, separation, cardinality, integer comparisons and the all-powers cubic bound. The real supremum is represented by its strict rational lower cut. The identification of the root with the cosine expression, external certificate provenance, the construction of the comparator codes, the exact order of the Python encoder, optimality in the 668-row graph, the search trajectory and the separate results on rounding, projections, inertia, tensors, autocorrelations, matrix rank, paired constructions, signed symmetries and exact subgraphs are outside these Lean claims. The [independent numerical replays](../README.md#replay-prior-work) address the external comparison. No claim of equality for the capacity is made.
