# A Lean 4 certificate for the seven-cycle

The target is stated separately in [Acceptance.lean](Acceptance.lean). It fixes the three integers for the new code, the first published code and Casey-allard's cycle 23. It also fixes the numerator $a$ of the lower endpoint with denominator $10^{30}$. A change to the data which changes the count or bracket requires a new statement.

## Coverage

- [Checkpoint.lean](Checkpoint.lean) is the independently pinned intermediate result. It uses [the smaller code](../data/checkpoint.json.gz) and [its exact report](../data/checkpoint.json), with rate strictly above $3.258840779684074841572139967079$. All 107 modules compiled, and the eleven axiom checks passed. See the [build report](compact-audit.json) for the number of separate kernel replays recorded at the time of that run.
- [Upper.lean](Upper.lean) passed its standalone build and replay in all dimensions.
- [Acceptance.lean](Acceptance.lean) is the statement for the largest numerical certificate. The two new numerical codes of lengths 15 and 20 have passed compilation and kernel replay. All 49 modules of the conditional assembly also passed kernel replay. The full proof still requires discharging the remaining numerical hypotheses. The two targets have distinct populations, expressions and proof reports.

## Check the proof

Use Python 3.11 or newer and the Lean distribution pinned by [lean-toolchain](lean-toolchain), including its kernel replay tool. The proof uses the standard library only. Run in this directory.

```sh
python3 -B build.py --compact --replay
python3 -B build.py --replay
```

The first line selects the intermediate result in `../.work/lean-compact`. The second checks the strongest target.

The default build directory is `../.work/lean`. For a fresh run pass `--out` with a new empty directory. Rerun the same command to resume. The build checks the toolchain, regenerates the proof sources, checks for unsupported declarations and compiles in dependency order with warnings treated as errors. It records hashes of the Lean sources, dependencies and compiled modules in the build directory. It audits eleven statements with `#print axioms`. The allowed dependencies are the standard Lean principles of propositional extensionality, choice and quotient soundness. With `--replay`, the checker replays each project module in a separate process with its imports loaded. A successful build writes `proof-report.json` in that directory.

For just the all-powers upper comparison, no numerical witness is needed.

```sh
python3 -B build.py --upper-only --out ../.work/ceiling --replay
```

To check the expression independently of the large numerical files, run `python3 -B build.py --assembly-only --replay`. This gives a conditional result with the side-code statements and counts as hypotheses.

The numerical checks take considerably longer than the standalone Python verification. For example, `--through Book7` stops after a partial build. Omit that option to reach the public theorems. The option `--books 6 7` checks just those two side codes and their dependencies. With that option, `--side-data PATH` selects an alternate side-code file. Neither partial run checks the endpoint. Use `--jobs 4` when sufficient memory is available to process independent proof files concurrently. The generated sources and logs remain in the chosen build directory. Rebuild in a fresh directory when the previous cache is untrusted.

## What is proved

- [Capacity.lean](Capacity.lean) defines a code by a function from $m$ messages to $d$ letters in $\{0,\ldots,6\}$. Every two different messages must admit an output coordinate with difference $2$, $3$, $4$ or $5$ modulo seven. This implies injectivity.
- [Maximum.lean](Maximum.lean) bounds $m$ by $7^d$ using base-seven numerals and the finite pigeonhole principle. It proves that each maximum $\alpha(d)$ exists and is attained. `C7.lower_iff` identifies the existential definition of a strict lower bound $a/b$ with $b>0$ and the existence of a positive $d$ satisfying $a^d<\alpha(d) b^d$.
- `C7.seven_cycle_code` and `C7.alpha_700` give a code of size $M$ and $M\le\alpha(700)$. `C7.exact_bracket` gives $a^{700}<10^{21000}M<(a+1)^{700}$. `C7.strict_comparison` compares with the integer $K$ of cycle 23 and `C7.strict_chain` also checks the intermediate count $M_0$.
- `C7.capacity_lower` and `C7.capacity_cut` give the strict lower bound in the two equivalent formulations. For nonnegative rationals, comparison with the real supremum is exactly this cut. Indeed a number is strictly below a supremum precisely when some member is greater, and raising both sides of a nonnegative comparison to a positive integer power preserves strict order.

## Proof structure

[Words.lean](Words.lean) proves the product and union rules, and converts a valid list into a message encoder. [Masks.lean](Masks.lean) and [Physical.lean](Physical.lean) relate base-seven words to bit sets, their closed neighborhoods and tests of physical separation. [Parity.lean](Parity.lean) proves the concatenation rule for possible parities and the counting identities. [Rows.lean](Rows.lean) and [Certificates.lean](Certificates.lean) justify the column masks, row isolation and checked sums.

[The numerical generator](generate.py) emits proofs for the concrete letters. It groups the ten-letter code by identical fibres and applies the specified signed permutation to the longer inputs before encoding their points. The arithmetic uses kernel reduction. For large columns [Thin.lean](Thin.lean) allows overestimates of the possible contacts. The auxiliary [lists of omissions](omissions.json.gz) specify which label pairs to prove separated in each column. The kernel checks disjoint position masks, every listed separation, coverage by the omitted labels and the final intersection of all column masks. The lists are optional. If absent the generator checks the full pair tables. The packed tables are witnesses to the Lean checks. Incorrect numerical witnesses cannot by themselves prove the final type.

[The assembly generator](compose.py) shares repeated subexpressions of the 22,001 products. [Marks.lean](Marks.lean), [Pieces.lean](Pieces.lean) and [Weights.lean](Weights.lean) support a proof of separation for the assembly and a separate calculation of its population. The proof is first made conditional on ten independently specified side codes for the full target and eight for the checkpoint. The alternative codes of the same width have distinct names. Only the two parts of the very same numerical code receive an automatic separation proof. The generated endpoint supplies the actual codes to close the hypotheses. [Opposite.lean](Opposite.lean) proves separation of the two ordinary parities for the changed occurrences, independently of the bracketing of the products.

## All powers

[Positive.lean](Positive.lean) proves closure under restriction and entrywise products for matrices represented by sums of rank-one squares with nonnegative weights and positive denominators. [CycleKernel.lean](CycleKernel.lean) gives such a representation for the centered seven-cycle matrix in the last section of the paper. [Upper.lean](Upper.lean) takes products and restricts the result to an arbitrary independent set.

For integers $a,b$ with $b>0$, $3b<a\le 7b$ and $a^3+7ba^2-49b^2a+49b^3\ge0$, `C7.Lovasz.all_powers` proves $\alpha(d)b^d\le a^d$ for every $d$. The statements `upper_bracket` and `ceiling` in the same namespace certify the polynomial signs and the upper comparison with denominator $10^{36}$.

## Scope

The proof concerns existence, separation, cardinality, integer comparisons and the all-powers cubic bound. The real supremum is represented by its strict rational lower cut. The identification of the root with the cosine expression, external certificate provenance, the construction of the two earlier codes, the exact order of the Python encoder, the search trajectory and the separate results on rounding, projections, inertia, tensors and matrix rank are outside these Lean claims. The [independent numerical replays](../README.md#replay-prior-work) address the external comparison. No claim of equality for the capacity is made.
