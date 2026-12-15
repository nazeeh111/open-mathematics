# A Lean 4 certificate for the seven-cycle

The target is stated separately in [Acceptance.lean](Acceptance.lean). It fixes the integer population, the initial 39-, 32- and 25-version counts, the whole-component predecessor, Du’s count, the first published project code and Casey-allard’s cycle 23. It also fixes the numerator $a$ of the lower endpoint with denominator $10^{30}$. A change to the data which changes the count or bracket requires a new statement.

## Coverage

- [Checkpoint.lean](Checkpoint.lean) is the independently pinned intermediate result. It uses [the smaller code](../data/checkpoint.json.gz) and [its exact report](../data/checkpoint.json), with rate strictly above $3.258840779684074841572139967079$. All 107 modules compiled and passed separate kernel replay. The eleven axiom checks passed. See the [audit](compact-audit.json).
- [Upper.lean](Upper.lean) passed its standalone build and replay in all dimensions.
- [Placement.lean](Placement.lean) proves the 32-version result above $3.258840853818474285442441601139$. All 356 modules passed kernel replay and the thirteen audited declarations use only the standard principles listed below. See the [audit](placement-audit.json).
- [Acceptance.lean](Acceptance.lean) is the separate statement for the 39-version witness. It uses twelve numerical side codes, four directed comparisons and the same all-powers upper theorem. The numerical verification is independent of Lean.

## Check the proof

Use Python 3.11 or newer and the Lean distribution pinned by [lean-toolchain](lean-toolchain), including its kernel replay tool. The proof uses the standard library only. Run in this directory.

```sh
python3 -B build.py --compact --replay
python3 -B build.py --placement --replay
python3 -B build.py --replay
```

The first two commands select the intermediate results in `../.work/lean-compact` and `../.work/lean-placement`. The last checks the strongest target.

The default build directory is `../.work/lean`. For a fresh run pass `--out` with a new empty directory. Rerun the same command to resume. The build checks the toolchain, regenerates the proof sources, checks for unsupported declarations and compiles in dependency order with warnings treated as errors. It records hashes of the Lean sources, dependencies and compiled modules in the build directory. It audits fifteen statements for the largest target, thirteen for the placement and eleven for the checkpoint with `#print axioms`. The allowed dependencies are the standard Lean principles of propositional extensionality, choice and quotient soundness. With `--replay`, the checker replays each project module in a separate process with its imports loaded. A successful build writes `proof-report.json` in that directory.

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

The proof concerns existence, separation, cardinality, integer comparisons and the all-powers cubic bound. The real supremum is represented by its strict rational lower cut. The identification of the root with the cosine expression, external certificate provenance, the construction of the comparator codes, the exact order of the Python encoder, the search trajectory and the separate results on rounding, projections, inertia, tensors, autocorrelations, matrix rank, paired constructions, signed symmetries and exact subgraphs are outside these Lean claims. The [independent numerical replays](../README.md#replay-prior-work) address the external comparison. No claim of equality for the capacity is made.
