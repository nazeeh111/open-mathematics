# Formal checks for the matching construction

The [paper](../matching/main.pdf) proves $\Theta(C_7)>3.258852129545237$. Its first two-sided schedule gives $3.258851288707$. The preceding [two-pool version](https://github.com/nazeeh111/open-mathematics/tree/7681ab9a0fd9be6d22d02e5e2c314e0019016aba/problems/40-shannon-capacity-c7/matching) gave $3.258850451860$. There are separate Lean 4 results for the final integer test, for alignment subject to local hypotheses, for counting permutations and types and for conversion of a separated partial code to an ordinary code. The construction of the scheduled partial code is proved in the paper and has no end-to-end Lean proof.

## Two-sided schedules

Run with the pinned toolchain from this directory. Use different output directories for the different sets of generated declarations.

```sh
python3 -B confirm_marks.py ../.work/verified-both --both
python3 -B confirm_marks.py ../.work/verified-tuned --tuned
python3 -B confirm_marks.py ../.work/verified-select --select
python3 -B confirm_marks.py ../.work/verified-inner --inner
python3 -B confirm_marks.py ../.work/verified-quartets --quartets
python3 -B confirm_marks.py ../.work/verified-ports --ports
python3 -B confirm_marks.py ../.work/verified-prices --prices
python3 -B confirm_marks.py ../.work/verified-branches --branches
python3 -B confirm_marks.py ../.work/verified-shapes --shapes
python3 -B confirm_marks.py ../.work/verified-products --products
python3 -B confirm_marks.py ../.work/verified-paired --paired
python3 -B confirm_marks.py ../.work/verified-rebalance --rebalance
python3 -B confirm_marks.py ../.work/verified-revised --revised
python3 -B confirm_marks.py ../.work/verified-offers --offers
```

The [block expansion](../audit/spread.py) gives the pre-multiplier sums and the 36 weighted request counts per signature. For the [first schedule](../matching/both-plan.json), the [replay report](both-audit.json) covers 392 closed statements with no axiom dependencies. These comprise two statements about the threshold and the total, 21 cross-power comparisons with finite counts, 36 balances, and 333 gain floors. The signed basis is handled in natural numbers by separating the positive and negative terms in each multiplier and checking their exact difference. The [299-signature schedule](../matching/tuned-plan.json) of Corollary 6.2 has a [separate replay report](tuned-audit.json). Its 358 closed theorems include all 36 balances, 299 gain floors, 21 comparisons, the strict threshold increase and the total. Each has no axiom dependencies. The generated file was checked against the expanded table again after an interrupted file read during the checker run. Replaying the compiled module succeeded.

For the [internal codes](../matching/inner-plan.json) at $3.258851873685$, [356 closed statements](inner-audit.json) passed kernel replay with no axiom dependencies. These comprise 297 gain floors, 36 type balances, 21 comparisons with stated finite counts, the total and the strict increase of the cutoff over $3.258851396575$. The generator checks the signed differences in the gain multipliers and the positivity of the quantities involved. Each result starts at the expanded sums.

In Theorem 8.1 the [last calculation](prices-audit.json) at $3.258852000221$ passed 356 closed checks and a separate kernel replay with no axiom dependencies. Its 297 gain tests use the exact table produced from the [prices plan](../matching/prices-plan.json) and [totals](../matching/prices-totals.json). The 36 balance tests and 21 direct comparisons are separate declarations. The other two statements compare the threshold with $3.258851982145$ and check the total. Each run generates its own `Settlement.lean` and records the input, table and proof digests.

For Theorem 9.1 the [first](branches-audit.json) and [second](shapes-audit.json) tables each have 356 declarations. The [last](products-audit.json) at $3.258852020451$ has 350, comprising 291 gain floors, 36 balances, 21 direct comparisons, the threshold comparison with $3.258852018161$ and the total. The checks use `decide +kernel` and pass separate replay with no axiom dependencies. The [order choice](select-audit.json) and the first two tables of Theorem 8.1 also have reports for [the four-entry lists](quartets-audit.json) and [the new five-letter sets](ports-audit.json).

The [33 groups](paired-audit.json) and [46 groups](rebalance-audit.json) in Theorem 10.1 have 350 declarations each, under the same breakdown. In particular the second set of tests uses the 291 expanded sums at $3.258852122977$ and compares directly with $3.258852084906$. The comparison with earlier thresholds at unequal lengths uses the separate lemma `grid_compare`.

Theorem 10.3 has [350 statements](revised-audit.json) at $3.258852123322$ and [354](offers-audit.json) at $3.258852124626$. The second set uses 295 signatures, with four additional ordered pairs of types ending in pool 18. Each replay includes the strict increase from the immediately preceding threshold.

The `both` and `tuned` reports record the [earlier expansion program](https://github.com/nazeeh111/open-mathematics/blob/004f591a8f2dcf05e36ddf692dcf8927b6a3be93/problems/40-shannon-capacity-c7/audit/spread.py). Its later extension to Theorem 7.1 changes the `inputs` digest for these two plans. Likewise the extension to Theorem 8.1 changes the input digest from the [earlier version used for the internal codes](https://github.com/nazeeh111/open-mathematics/blob/07db919dc5e5a4a19c0be695aa00807ab70da568/problems/40-shannon-capacity-c7/audit/spread.py). The [next version](https://github.com/nazeeh111/open-mathematics/blob/5cff250eaae912bf14c87a22ccad2adebaceeaa2/problems/40-shannon-capacity-c7/audit/spread.py) was used for `ports` and `prices`. Intermediate revisions added tests for the thresholds in Theorem 9.1. These changed the input hash during the replays of `select`, `quartets`, `branches` and `shapes`. For `products` the generator used [the version before the two-slot extension](https://github.com/nazeeh111/open-mathematics/blob/9b23a935b405889254f9ac02833ccf4b8a4ee461/problems/40-shannon-capacity-c7/audit/spread.py). Compare the table and proof hashes separately.

These arithmetic declarations take the expanded sums as inputs. The pair checks, extraction of those sums and the scheduling argument are separate.

## Integer test for the preceding two-pool version

Run the following from this directory with the [pinned Lean distribution](lean-toolchain) and Python 3.11 or newer.

```sh
python3 -B confirm_marks.py ../.work/verified-counts
```

The [generator](confirm_marks.py) first runs the [full expansion](../audit/expanded.py) to produce one row for each of the 295 ordered signatures. A row consists of a list of zero-based type indices, its unscaled integer sum $V_\sigma$, and the 36 sums $\sum_z N_{\sigma,z}r_s(z)$. The type index of pool $k$ and role $a$ is $2(k-1)+a$ with roles P and Q numbered 0 and 1. The expansion and the passage from geometric data to this table are external computations. Run the [two geometric checks](../matching/README.md#verification) as well.

Lean checks the following 333 propositions on the integer table, [plan](../matching/labels-plan.json) and [counts](../matching/labels-totals.json).

- `higher` checks the strict increase of the numerator over the one-pool version and the upper test $t<4$.
- `normalizer` checks $0<Z=\sum_\sigma C_\sigma V_\sigma$.
- `balance0` through `balance35` check the positive totals, positivity of both prices and equality of supply and demand, including multiplicities.
- `gain0` through `gain294` check each multiplier and row weight for positivity, check the exact divisions defining two-mark multipliers, and bracket every gain between its recorded floor and the next grid point. Every floor exceeds $10^{23}$ in units of $10^{-35}$.

The proof terms use `decide +kernel`. A separate `leanchecker` replay and `#print axioms` checks passed with **no axiom dependencies** for these declarations. The [report](matching-audit.json) includes the SHA-256 digests of the expanded table and the generated `Settlement.lean`. The output directory contains the source, table and logs. Existing tables are keyed by the input digest. Use a new directory to check from scratch.

## Conversion and comparison

After the [main Lean build](README.md#check-the-proof) with output directory `../.work/lean`, run the commands below from this directory. Adjust `out` if the earlier build used another location.

```sh
out="$PWD/../.work/lean"
mkdir -p "$out/extra"
export LEAN_PATH="$out:$out/extra"
for m in Marked Mean Alignment Pool Multinomial Realization Contacts Coupled Batch BatchTable Ends Budget Across Wide Ledger Depth ExposureTree PathCount
do
  lean -DwarningAsError=true -j1 -o "$out/extra/$m.olean" "$m.lean"
  (cd "$out/extra" && leanchecker -v "$m")
done
```

[Marked.lean](Marked.lean) proves `from_weight` under the hypotheses of a separated partial code in five-letter groups, no all-free member and strict weight gain. It supplies a finite existence result, with its own choice of length. The lemma `restrict` cuts a larger code down to the prescribed integer size. The lemma `grid_compare` proves $M^e>K^d$ whenever $d>0$, $e\ge100$ and the two floor-plus-one counts come from strictly increasing rates of denominator $10^{30}$ with the earlier rate at least 3.

[Mean.lean](Mean.lean) proves the discrete arithmetic-geometric mean comparison used in the earlier marked constructions. Both modules passed replay. The checked declarations `from_weight`, `grid_compare` and `C7.Mean.strict` use only `propext`, `Classical.choice` and `Quot.sound`.

[Realization.lean](Realization.lean) proves the integer recurrence bound `stages`, the exact-length restriction `finite_code` and `scheduled_code`. The last combines the comparison theorem with the restriction. For a template of $D$ five-letter groups it constructs exactly $\lfloor(c/10^{30})^{5mD}\rfloor+1$ messages in $5mD$ letters. It assumes a common schedule, a local separation rule, a fixed input and complete readout at the root, nonempty fixed parts in each template, a duplicate-free list of members and the two integer weight inequalities. The paper proves these hypotheses in the application. The three results passed kernel replay and use only standard Lean axioms.

## Specialized tables

After the command above, keep `LEAN_PATH` set and run the following from the same directory.

```sh
for v in branches shapes products recombined
do
  python3 -IB confirm_contacts.py "../matching/$v-plan.json" "../.work/contacts-$v" --replay
done
```

[Contacts.lean](Contacts.lean) defines the product rule for weighted counts of partial words by parity contact and proves separation from the opposite parity. The [generator](confirm_contacts.py) emits the physical five-letter data, expressions for the unions and products, proofs that each union is separated and proofs of the required comparisons. The [first](branches-contacts.json), [second](shapes-contacts.json) and [third](products-contacts.json) reports cover 418, 422 and 422 declarations. They include one check per input key, 207 comparisons between outputs, 99 applications of the role and counting theorem and 99 profile evaluations at radix $2^{1024}$. The kernel replays use only `propext`, `Classical.choice` and `Quot.sound`.

The [recombined table](recombined-contacts.json) in Theorems 12.1 and 13.1 adds one physical input, Pulikkoonattu’s 19-word component. It has 223 nodes. Lean checks 18 input declarations, 207 comparisons, 99 role and counting applications and 99 profile evaluations. All three modules passed `leanchecker`. The 423 checks concern the local product codes. The count of the assignments across the entire tree and the data-to-code argument still use the written proof.

The generated declarations concern the concrete lists and expressions emitted into Lean. Parsing the plans, identifying those lists with the intended external data, using the tables in the larger construction and decoding the packed counts are separate steps. The [point-based](../matching/leafdag.py) and [cube-based](../audit/signed.py) checks and the proof in [Section 9](../matching/refinement.tex) address those steps.

## Two distinguished entries

[Coupled.lean](Coupled.lean) treats the three visible states P with the second mark absent, QP and QQ. It proves that two different states have opposite visible tags, that the three weighted classes partition the four role pairs and that distinct joint words written in common positions separate. The lemma `C7.Coupled.joint` supplies the request implication of `Tree.Local` given the routing of the request to one book at common positions under equal inputs. The six checked declarations passed replay using at most `propext`, `Classical.choice` and `Quot.sound`.

The [group checker](../audit/couplings.py) verifies the actual heads of the slots in the four-row groups. The full geometric checks include comparisons with all other rows. These checks and the routing of the parent entries for the particular plans remain external.

## Alignment

[Alignment.lean](Alignment.lean) proves `C7.Delay.Tree.separated` and `C7.Delay.Tree.toCode`. If two assignments have no separating coordinate, equal inputs at a node determine equal outputs. The proof uses induction on the rank of the node, the step of the matching and the child within that step. A common prefix of supply tags forces the needed addresses to agree before the current roles are compared. This handles an arbitrary number of successively revealed marks. Both declarations passed replay and depend only on `propext`, `Classical.choice` and `Quot.sound`.

The hypotheses in `Tree.Schedule` specify how to route children and recover roles from their replies. The hypotheses in `Tree.Local` concern the tests between rows, joint words at a common address and completion within a row. The root must have fixed input and recover the assignment from its output. Instantiating those hypotheses for the plans, deriving the expanded tables, combining the schedule entries across the tree and proving the endpoint estimates for its parameters remain outside the Lean coverage.

## Matching counts

[Pool.lean](Pool.lean) formalizes one pool in one step of the [counting proof](../matching/count.tex). Start with any ordered list of ranks carrying roles $P,Q$ or a spare tag. The recursion draws a rank without replacement for each successive place. It counts distinct positions with the same role separately. For a list of required group counts $(a_g,b_g)$, put $a=\sum_g a_g$, $b=\sum_g b_g$ and let $m$ be the number of spare ranks. The theorem `C7.Pool.matching` proves the exact count identity

$$
 N_{\rm pass}\binom{a+b+m}{m}\binom{a+b}{a}
 =N_{\rm all}\prod_g\binom{a_g+b_g}{a_g},
 \qquad N_{\rm all}=(a+b+m)! .
$$

It allows any set of spare ranks, including ranks released by earlier children. The checked statements `bin_fac`, `total`, `count` and `matching` use `propext` and `Quot.sound`.

[Multinomial.lean](Multinomial.lean) proves the cancellation identity `C7.Pool.collapse` when arbitrary coarse classes are refined into subclasses. The theorem `C7.Pool.multinomial` gives both type estimates for every list of counts $c_i$, including zero entries. With $n=\sum_i c_i$ and $k$ the list length, it proves

$$
 \binom n{(c_i)_i}\prod_i c_i^{c_i}\le n^n
 \le (n+1)^k\binom n{(c_i)_i}\prod_i c_i^{c_i}.
$$

The proof uses a factorial comparison for the largest binomial term and then splits off one class at a time. Both modules passed separate kernel replay. The checked declarations in `Multinomial.lean` use only `propext`, `Quot.sound` and `Classical.choice`.

## An interior batch at the certified prices

[Batch.lean](Batch.lean) combines the weighted multinomial bound, the supply frequencies and the gain inequalities. [BatchTable.lean](BatchTable.lean) reduces the hypotheses to a finite table of row sums. To instantiate the result, keep `LEAN_PATH` as above and use the output directories of the corresponding `confirm_marks.py` runs.

```sh
for v in paired rebalance revised offers
do
  python3 -IB confirm_batch.py "../.work/verified-$v" --label "$v"
done
```

Write $D=10^{30}$, $G=10^{45}$, $f=10^{12}$ and $g=f+1$. The price numerator is $x_s=D$ times the price of type $s$. Use the row multipliers $C_\sigma$, sums $V_\sigma$, pool counts $B_s$ and total $Z$ from the [integer certificate](../matching/integer.tex). Choose any $k>0$ and any lists of natural numbers $N_{\sigma,z}$ summing to $V_\sigma$ in each row. Put

$$
 m_{\sigma,z}=k C_\sigma N_{\sigma,z},\qquad
 w_\sigma=k C_\sigma V_\sigma,\qquad
 W=kZ,\qquad U_s=kB_s.
$$

Let $J$ be the total length of these lists. For pool $i$ write $a_i=U_{(i,P)}$ and $b_i=U_{(i,Q)}$. The generated theorem `C7.CheckedBatch.batch_estimate` proves

$$
\begin{aligned}
 &(gG^6)^W\prod_i \binom{a_i+b_i}{a_i} x_{(i,P)}^{a_i}x_{(i,Q)}^{b_i}\\
 &\quad\le (W+1)^{|\Sigma|+J} f^W D^{\sum_s U_s}
    \binom{W}{(w_\sigma)_\sigma}
    \prod_\sigma\left[
      \binom{w_\sigma}{(m_{\sigma,z})_z}
      \prod_z N_{\sigma,z}^{m_{\sigma,z}}\right].
\end{aligned}
$$

This gives the factor $(1+10^{-12})^W$ before the displayed polynomial loss and the cost of spare ranks. The list lengths in the loss are those of the refinement, even when only one sum per signature is given to Lean. The [first](paired-batch.json) and [second](rebalance-batch.json) replays for Theorem 10.1 check the total, membership in the pools, equality of tag counts and sufficient gain for all 291 signatures without axiom dependencies. The batch inequality uses only `propext`, `Classical.choice` and `Quot.sound`. Both use the same generated source, with different imported `Settlement` modules.

The two tables of Theorem 10.3 have separate replays for [the five changed lists](revised-batch.json) and [the additional second supplies](offers-batch.json). They also discharge `table_limits` with no axiom dependencies, including $0<Z\le2^{30000}$, the bound on the number of signatures and the range of the rate. Their `leaf_estimate` and `scale_estimate` instantiate the leaf and polynomial bounds below.

The estimate concerns the product of counts after the signature multinomial has been formed. Identifying the refinements with the geometrically allowed choices, interpreting the price factors as actual demands, scheduling the whole tree and paying for the exceptional batches, leaves and root are separate steps of the [paper](../matching/count.tex).

## Leaves, spare places and the average over schedules

[Ends.lean](Ends.lean) derives `leaf` from the batch estimate by bounding the signature multinomial by $|\Sigma|^W$ and dropping the role binomials. This pays for the prescribed order at a leaf. The theorem `spare` proves

$$
\binom{a+m}{m}\le (16r)^m
\qquad (r>0,\ a\le 2rm)
$$

in integers. One way to see it is to keep the $a$-th term in the expansion of $(2r+1)^{a+m}$. The inequality $(2r+1)^r\le 2(2r)^r$ bounds the ratio over each of at most $3m$ groups of $r$ factors. Here $a=Wb_k$, $m=m_i$ and $r=R=10^{40}$. In particular $a\le 2W$ and $W\le Rm_i$.

[Budget.lean](Budget.lean) gives a second estimate of the losses, without logarithms. Write $T=F^h$, $S=10^{500}ZT$, $F=10^{80}$ and $h=10^{24}$. Over the internal nonroot nodes put

$$
 E=\sum_{i=1}^{h-1} F^i W_i,\qquad
 K=\sum_{i=1}^{h-1} F^i q L m_i .
$$

The copy bounds in Section 4 imply $E\le S$ and $K\le S$ since $(h-1)/L<1$ and $147456(h-1)/R<1$. Take $P=2(J+|\Sigma|+1)LT$ to cover the polynomial factors, including a separate distribution of alternatives within each batch. The estimate `scale` proves $(S+1)^P\le2^S$ using $P\le 2\cdot 10^{30}LT$ and a bound on the number of bits of $Z$. The loss used in `surplus` is

$$
 \mathcal L=(S+1)^P19^E(16R)^K333^S4^{2100(2E+K+4S)}.
$$

In order, these factors pay for the type estimates, the first step without a preceding batch, the spare ranks, the signatures at leaves and all fixed completions. With $f=10^{12}$ and $j=(10^{24}-1)S$, Lean proves $2^{10^{11} S}\mathcal L f^j < (f+1)^j$.

[Across.lean](Across.lean) takes a finite list of schedules with natural weights of positive sum. Suppose their average partial-code weight is at least $(f+1)^j/(\mathcal L f^j)$, in the equivalent integer form in `from_average`. Lean selects a schedule, proves no member can be entirely free, proves both weight conditions of `Realization.finite_code` and gives exactly $\lfloor t^{mn}\rfloor+1$ words at length $mn$ for $m\ge10^{40}$. Here $n$ is in letters, five times the row length in Lean. This uses an upper bound $n\le10^{28}S$, the hypotheses on the losses above, fixed row length, distinct assignments and the local, routing and root conditions of `Alignment.lean`.

All three modules passed kernel replay using only `propext`, `Classical.choice` and `Quot.sound`. The main remaining counting step is to derive the aggregate average from the actual schedule and the constituent counts. The paper proves it by summing over proposed instructions and revealing the permutations in order. The assignment of geometric data to the formal row, list and routing hypotheses is also external.

## Copy counts and integer products for up to 63 pools

[Wide.lean](Wide.lean) allows 64 first-step choices and 16,384 signatures. With $2K\le S$ and $E\le S$, the increased loss
$$
 (S+1)^P64^E(16R)^K16384^S4^{2100(2E+K+4S)}
$$
is bounded by $\mathcal L$ above with $K$ replaced by $S$. This is the loss used in Section 11.

[Ledger.lean](Ledger.lean) proves the product estimate batch by batch. Interior batches can prescribe all alternatives separately. For each signature the prescribed counts add to the counts for the whole node, since the batch size is divisible by $Z$. The hypothesis `admissible` asks for a refinement of each weighted row with the right sum and a positive scaling factor. At a leaf, `one` uses the estimate without the multinomial for choosing signatures. The other inequality in `from_batches` involves the raw products of integer factors, before replacing them with their gain lower bounds.

[Depth.lean](Depth.lean) sums the copy counts after multiplying each count by the number of nodes at its depth. In order, `fits` uses the bounds on copies, first batches and spare places. Then `endpoint` proves the length and charge bounds, including $2K\le S$. The theorem `polynomial` bounds the product of type losses given the total batch sizes, the maximum exponent per batch, the size lower bound $10^{500}Z$ and $Z\le2^{30000}$. The theorem `from_levels` gives the ordinary code, with exact floor-plus-one cardinality, from these data, the checked batch conditions, the raw average inequality and the routing and local assumptions.

These three modules passed `leanchecker` with dependencies contained in `propext`, `Classical.choice` and `Quot.sound`. The theorem does not on its own extract a table from the words, build the tree of schedules or establish the raw counting inequality for those schedules. These steps use the geometric checks and the paper.

## Counting schedules by successive choices

[ExposureTree.lean](ExposureTree.lean) proves how to combine conditional estimates in a finite tree. Each node carries a nonnegative integer mass after common scaling. At each step the sum of the children's masses must dominate the current mass times a stated ratio. The children may depend on everything exposed so far. The lemma `ranks` obtains the local inequality for a pool from the permutation count in [Pool.lean](Pool.lean), assuming the stated group profile and child count. The lemma `collect` uses distinct terminal outcomes. The lemma `schedules` rewrites the resulting sum over pairs of schedule and member as the weighted sum of the scores of schedules.

[PathCount.lean](PathCount.lean) separates the factors for choosing rows, assigning signatures and matching roles. It checks their products against [Ledger.lean](Ledger.lean) for interior batches and leaves. Its lemma `raw` proves the required estimate on the weighted sum, given a tree with these local inequalities, the starting mass, distinct valid terminal outcomes and a permutation grouping the chronological factors with sufficient products.

Both modules passed kernel replay with dependencies contained in `propext`, `Classical.choice` and `Quot.sound`. The resulting argument is conditional. Constructing the exposure tree from the actual schedules, proving the placement and comparison hypotheses for the concrete rows and extracting the numerical terms from the words are among the steps still supplied by the paper and executable checks.

## The length determined by the retained table

[Heights.lean](Heights.lean) defines the bottom-up recurrence (7) in units of one copy. The index $r$ counts levels above the leaves. The first nonroot level has index $r$ when the height is $r+1$. The proof multiplies each count by the number of nodes at that depth. It checks the extra copies, spare places, root bound, the length sum in (13) and positivity.

[RowBatches.lean](RowBatches.lean) creates the list of batches from that same height. At each nonleaf there are $10^{40}$ batches. It derives the total interior and boundary counts and checks the size of each batch and the exponent in its counting loss.

[ExactLength.lean](ExactLength.lean) computes the weight of signatures of length two and the total number of places from the table. It proves the bounds needed by the recurrence for any table with at most two tags per row. The theorem `C7.ExactLength.code` then obtains the ordinary code of size $\lfloor t^d\rfloor+1$ at the resulting $d$, given the checked ledger, the actual list of alternatives refining that ledger, the price and size conditions, the local comparison hypotheses and the schedule count formulated in `PathCount.accounted`. It uses the fixed height $10^{24}$, $2,100$ letters per copy and $10^{40}$ continuation periods.

All three modules passed independent kernel replay in Lean 4.36.0 with dependencies contained in `propext`, `Classical.choice` and `Quot.sound`. To repeat the check after the preceding modules are on `LEAN_PATH` using absolute paths, run the following from this directory with a fresh output directory.

```sh
build=$(mktemp -d ../.work/height-check.XXXXXXXX)
export LEAN_PATH="$(cd "$build" && pwd):$LEAN_PATH"
for module in Heights RowBatches ExactLength
do
  lean -j1 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" || exit 1
  (cd "$build" && leanchecker -v "$module") || exit 1
done
```

The proof still takes the geometry, schedule realization and local counting steps as hypotheses. The arithmetic bound for the latest matching construction is not an unconditional Lean theorem.

## A common bit and two conditional menus

[Phases.lean](Phases.lean) treats each address as a finite list of instructions with integer ticket counts in each phase. An observation is either an instruction index or no test. The theorem `phase` evaluates the sum over the entire schedule, including unused addresses. For a specified bit it gives the product of the corresponding conditional counts. The theorem `fair` gives the total mass $2D^k$ for $k$ addresses with $D$ tickets in each menu. Together these identities supply the factor $1/2$ exactly once, including at $k=0$. The theorem `fixed` shows that two passing proposals for the same schedule agree on the bit, and `down` checks rounding the right factor down after division by two.

For a local replay use the loop above with `Phases` as the sole module. This file imports only `Init`. The checked theorems use only `propext` and `Quot.sound`. The application to the geometry requires the distinct-address property and the correspondence between the proposed alternatives and a fixed schedule. These are proved in [the manuscript](../matching/partition.tex).

## From a retained table to the specified length

The [split-pool replay](confirm_partition.py) reads the table produced by [direct enumeration](../audit/partition.py). For the [shared policies of Theorem 11.6](shared-audit.json), the 840 distinct arithmetic statements have no axiom dependencies. These comprise the increase over the preceding threshold, 23 comparisons with explicit finite counts, the total, 88 type balances, 725 gain inequalities, the minimum threshold test and attainment of that floor. The split build imports previously checked statements. Its per-module theorem counts overlap.

Write $v_\sigma$ for the retained mass before scaling and $C_\sigma$ for its coefficient. With $Y$ the least common multiple of the coefficients, Lean checks $C_\sigma(Y/C_\sigma)=Y$ and uses $(Y/C_\sigma)v_\sigma$ in the batch table. The common denominator for the physical weights is $YG^6$. Demand columns are summed with all their multiplicities. The replay rejects replacing the total by $Z+1$.

The 25 further checks are in `CheckedBatch`, `AcceptPartition`, [`ApplyBatch`](templates/ApplyBatch.lean.in) and [`WithLength`](templates/WithLength.lean.in). They instantiate the batch, loss and exact-length results at the concrete prices. The proofs use at most `propext`, `Quot.sound` and `Classical.choice`. The theorem `from_assignments` still requires the actual refinement of these sums by physical choices, distinct members of equal length, schedules and local routing with faithful readout, and the accounting hypotheses of [`PathCount`](PathCount.lean). The proof of these facts for the concrete construction is in the paper.

For a replay, use the pinned Lean toolchain with the dependencies through [`ExactLength`](ExactLength.lean) on an absolute `LEAN_PATH`. Run in this directory. Save the rows once, then reuse the second command after an interruption.

```sh
mkdir -p ../.work
python3 -IB ../audit/partition.py --shared --rows ../.work/shared-rows.json \
    --checkpoint ../.work/shared.state
python3 -IB confirm_partition.py ../.work/shared-rows.json ../.work/verified-shared \
    --shared --split --resume
cmp ../.work/verified-shared/report.json shared-audit.json
```

The example uses the same Lean build as the report. A different platform can change the version string. Use a separate proof directory for a different table. The flag `--split` saves a module for each group of at most eleven balances. Only a successful compiler or checker exit publishes its reusable log.

## Unequal phase weights

[WeightedPhase.lean](WeightedPhase.lean) proves the exact finite mixture identity for any finite list of phases with integer weights. In the two-phase application, summing over complete arrays gives the number of tickets of the proposed phase times the product of its conditional counts. Unused addresses contribute their full mass. With no addresses the count is exactly the phase weight. Two passing observations of one schedule agree on the phase. The rounding lemma charges the phase weight once.

For [the unequal probabilities](../matching/biased-plan.json) the two ticket counts sum to $10^{15}$. In the example of policies 55 and 87 the offer of pool 32 and the first request are individually possible. The proof `incompatible` computes zero joint mass from the two menus, after collecting all other requests into one outcome. Identification of these menus with the input data is checked separately. The module passed kernel replay with dependencies contained in `propext` and `Quot.sound`. Use the loop above with `Phases WeightedPhase` to repeat the check.

## Four phases

[FourPhases.lean](FourPhases.lean) specializes the common phase identity to the exact four probabilities in [Theorem 15.1](../matching/mixture.tex). For any finite list of addresses, `count` gives the phase tickets times the product of conditional counts and `normalization` gives $10^{15}D^k$ for $k$ menus of mass $D$. The file proves the empty case, agreement on the proposed phase, and the rounding inequality. The entries of four actual menus give the millionth floors and exact support of the $4\times4$ event matrix in [Proposition 16.1](../matching/phasecost.tex). The [library check](confirm_library.py) compares the literal weights and menus with the plan at policies 3, 12, 87 and 92. It builds the 30 dependencies and entry modules of `ExactLength` and `FourPhases`, checks the imports and replays each module with `leanchecker`. All nine printed statements in `FourPhases` use at most `propext` and `Quot.sound`. Identifying the physical addresses, tensoring the support argument and proving the asymptotic information estimate are separate steps in the manuscript and [numerical checks](../audit/phase_cost.py).

For the retained table, the [four-phase report](mixture-audit.json) records 915 arithmetic statements with no axiom dependencies. There are 800 gains, 88 balances, 23 integer comparisons against explicit finite counts, one increase over the preceding threshold, one total and two checks of the minimum. The subsequent 25 checks instantiate the estimates through the length $d_{24}$. As above, the last implication still takes the physical interpretation, local alignment, faithful routing and the count of valid assignments as hypotheses. No new axiom or admission is used. The [earlier recursive bound](README.md) remains the strongest unconditional capacity lower bound in this formalization.

From this directory, with Lean 4.36.0 on the path, use the following commands. If a retained table was already obtained with `--rows`, use its path and omit the traversal. The split build can resume in the same proof directory for the same inputs. Start in an empty directory for a fresh replay.

```sh
mkdir -p ../.work
python3 -IB confirm_library.py ../.work/split-lib
export LEAN_PATH="$(cd ../.work/split-lib && pwd)"
python3 -IB ../audit/partition.py --mixture --rows ../.work/literal.json \
    --checkpoint ../.work/mixture.state
python3 -IB confirm_partition.py ../.work/literal.json ../.work/verified-mixture \
    --mixture --split --resume
cmp ../.work/verified-mixture/report.json mixture-audit.json
```

The reports below all include rejection of the incorrect total $Z+1$. The second column counts distinct arithmetic checks, excluding the same 25 subsequent checks for each application. Each table is identified by its full SHA-256 digest in the corresponding report.

| Table and replay option | Arithmetic checks |
|---|---:|
| [`--refined`](refined-audit.json) | 774 |
| [`--shared`](shared-audit.json) | 840 |
| [`--phased`](phased-audit.json) | 816 |
| [`--augmented`](augmented-audit.json) | 816 |
| [`--recombined`](recombined-audit.json) | 816 |
| [`--biased`](biased-audit.json) | 905 |
| [`--mixture`](mixture-audit.json) | 915 |
