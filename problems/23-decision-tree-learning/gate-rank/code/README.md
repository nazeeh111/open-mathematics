# Algorithms and deterministic checks

Use Python 3.10 or later. The learners use only the standard library. Run commands from this directory. A [worked call](../README.md#run-the-learner) uses the six-bit counterexample to choosing an arbitrary split with zero immediate increase in the extremal count. It returns a 12-leaf tree with no errors.

## Oracle and output

* Pass nonnegative integer `n`, integer leaf bound `size >= 1`, rational `0 < epsilon < 1` and a function `ask(x)` returning 0 or 1 on an integer input in `range(1 << n)`. Use `fractions.Fraction` for exact rational tolerances. Bit zero is the least significant. The oracle is a promised increasing function except for the general symmetry learner. The exact count learner takes no tolerance.
* Internal [nodes](trees.py) have a singleton mask `bit`. Prediction follows `high` if `x & bit` is nonzero and `low` otherwise. Leaves are integer labels. `trees.predict(tree, x)` evaluates the ordinary tree. `trees.summary(tree)` checks the absence of shared internal nodes and repeated path tests, verifies total mass one and returns leaf count and depth.
* Planning tables and prime lists may be shared. The output writer creates a new node at every test occurrence. The prediction tree needs no further membership calls. A trial returning `None` did not supply a tree at that budget. Success of a trial does not certify minimal structural parameters.

## Learning an interrupted scan

[Paper](../frequency.pdf) · [Four-switch example](../hidden-scan/) · [What is proved](../verification.md)

The new searches use adaptive membership queries on integer masks. They rely on fresh independent random bits in the probability proofs. With an increasing target, the exact searches accept only if all terminal labels and rules have been certified. A failed search returns `None`. It does not rule out another successful plan.

* [scan_order.learn](scan_order.py) takes `n, s, ask`. It tries numerical shapes, finds groups by two-variable restrictions, factors sampled truth tables, recovers the order of a row from comparisons and writes a tree by scanning up to the cap. The polynomial-time exact guarantee applies to the [constructed families](../frequency.pdf#page=3) for sufficiently large members. A table may cost $2^{\ell 10^h}$ operations. The screen on guesses bounds this quantity by a polynomial in $s$. The implementation is intended for proof and small tests. Even polynomial budgets can be enormous.
* [frequency.learn](frequency.py) takes `n, budget, delta, ask`. It searches intervals and subsets in the estimated influence order. Break ties by the bit index when pricing an offer. `prefixes=True` tries only initial segments. The paper gives the path budget and gap conditions under which the search succeeds.
* [trial_search.fit](trial_search.py) takes `n, budget, tolerance, ask` and returns a tree and an **estimated** error. The optional `margin` sets the influence precision. A `propose` function replaces the order search with independent proposals as in [Theorem 3.1](../frequency.pdf#page=7). Keep the target fixed throughout a run. With `monotone=False`, only the sampled or enumerated constant labels close a branch.

Try the OR of two disjoint conjunctions. The numbers in this example are small enough to enumerate all labels when estimating each mean.

```python
from fractions import Fraction
from trial_search import fit
from trees import predict, summary

def ask(x):
    return int((x & 7) == 7 or (x >> 3) == 31)

for budget in range(4):
    tree, estimate = fit(8, budget, Fraction(1, 16), ask)
    misses = sum(predict(tree, x) != ask(x) for x in range(256))
    assert misses == 256 * estimate
    print(budget, summary(tree), misses)
```

The numbers of mistakes are 39, 35, 31 and 0. The final tree has 19 leaves. Verified AND and OR terminals can add tests beyond the paid groups.

### Reproduce the scan checks

```sh
python3 -B verify_scan_order.py example
python3 -B verify_scan_order.py factor
python3 -B verify_scan_order.py orders
python3 -B replay.py --only window_example window_tables window_charges proposal_cost proposal_small proposal_rare proposal_sample incidence_score_gate incidence_score_board incidence_score_labels scan_order_orders scan_order_factor scan_order_example
node ../hidden-scan/check.cjs
```

The 33-bit run receives `Shape(8,3,0,2,0,6)` and sample limits `(12000,384,96)`. The labels depend on a hidden permutation. If the prescribed pair threshold misses the finite partition, a fallback adds edges by decreasing empirical count until eight components remain. The [test](verify_scan_order.py) then requires a valid partition, separate leaf occurrences and agreement of a direct evaluator at both extremes of every leaf. It found 68,900 leaves at depth 20. This is a finite illustration. The proof uses the default guesses and sample bounds.

To resume the [table census](verify_ranked.py), run `python3 -B verify_ranked.py tables --dimension 5 --start 0 --stop 100` and continue at `--start 100`. The upper index is exclusive. Counts over disjoint ranges add. The Python files use only the standard library. Node.js is needed only for the interactive check.

## Entry points

| Call | Use |
| --- | --- |
| `bounded.learn(n, size, epsilon, ask)` | [Bounded occurrence at every gate](#bounded-occurrence-at-every-gate). Uses adaptive memberships with no supplied formula or decomposition. |
| `paired.learn(n, size, epsilon, ask)` | [Accounting for failed tests](#accounting-for-failed-tests). Handles overlapping rows without a private mark under the paper's conditions. |
| `alternatives.learn(n, size, epsilon, ask)` | Deterministic [learner for nested groups](#nested-bounded-occurrence-gates). `guards.learn` is a simpler option marking positions that occur only once. |
| `pair_votes.learn(n, size, epsilon, ask)` | Deterministic [learner from changing edges](#learning-from-changing-edges). Use `minimal=True` for the additional bounded-occurrence guarantee. |
| `markers.learn(n, size, ask)` | Exact [search by comparing small rules](#comparing-small-rules). Efficient for bounded overlap with logarithmic control length plus group size. |
| `addresses.learn(n, size, ask)` | Exact [activation search](#hidden-addresses-and-pivot-orders). Time depends on the cost of finding the rules. |
| `prime_components.learn(n, size, epsilon, ask)` | Exact adaptive [group learner](#learning-from-groups-of-bits). |
| `frequent.learn(n, size, epsilon, ask)` | Fixed queries, uniform approximation. For this routine use a positive dimension and [check the sample size](#learning-from-groups-of-bits) first. |
| `adaptive.learn(n, size, epsilon, ask)` | Automatic deterministic trials without structural parameters. [Time and size derivation](../README.md#why-the-combined-entry-point-works). |
| `selector_exact.learn(n, size, epsilon, ask)` | [Exact selectors](#exact-selectors). The grouped control price can be large. It affects the search time. |
| `histories.learn(n, size, epsilon, ask, stats=None)` | [Weighted hitting sets](#weighted-hitting-sets). A fixed number of levels for hidden lower-level groups, with unbounded nesting through marked slots. |
| `sections.learn(n, size, epsilon, ask, stats=None)` | [Locate the surviving data inputs](#locating-gate-inputs). Default cap two, with separate trials for a common connective and the earlier price search. |
| `slot_search.learn(n, size, epsilon, ask, stats=None)` | Use prices and controls on hidden gate inputs. For price ranking alone add `ranked_only=True`. `slot_search.recover(n, size, ask)` returns the two complete prime lists, negative first. |
| `count_classes.learn(n, s, ask, stats=None)` | Construct an exact tree on incomplete lists of counted thresholds. No partition is supplied. The cost can be exponential with many singleton classes. |
| `fractional.learn(n, size, epsilon, ask)` | Grow two partial lists, combining extreme queries, frequency splits and error accounting. No threshold representation or degree bound is given. |
| `partial_gates.learn(n, size, epsilon, ask)` | Discover and plan on partial lists under disjoint substitution. Polynomial time for fixed height and fixed best-case sensitivity bound on all gate restrictions. |
| `incidence.learn(n, size, epsilon, ask)` | Exact or approximate learning using the bounded incidence pattern and chordal shortcut. For exact output pass `None` for the tolerance. |
| `faces.learn(n, size, epsilon, ask)` | Randomized polynomial-time trial. Discover coordinates from short minimal positive terms, then bias the collection toward ones on those coordinates. Defaults to one mask and threshold $1/s^2$. May return `None`. See [the sampling theorem and its limitation](../faces.pdf). |
| `shadow.learn(n, size, ask, count=k)` | Recover the multilinear polynomial by membership queries and optimize over residuals described by up to `k` subsets of monomials. To bound the recovery phase alone, use `shadow.recover(n, ask, limit=M)`. |
| `residual.learn(n, size, epsilon, ask, tau, count=k)` | Randomized collection by joint query probabilities, deterministic validation. Use `fourier=True` for the entirely deterministic trial. The output guarantee holds on success. The respective hypotheses for finding a tree are in [Theorem 1.1 and Section 2](../restrictions.pdf). |
| `rank_lifts.automatic(n, size, epsilon, ask)` | Extremal-point algorithm with an unknown leaf excess. At most `size` leaves when the target attains its extremal-point bound. |
| `rank_lifts.learn(n, size, epsilon, ask, exceptions=a, order=q, comparator=S)` | Trial with up to `a` exceptional leaves per sign. A good favorable set is a union of one to `q` global primes. Defaults are zero exceptions, one prime and `S=size`. The optional `trial_rank` tests the local comparison-function condition. |
| `learner.learn(n, size, epsilon, ask)` | Recover an increasing formula with disjoint inputs and a small number of interchangeable slot classes per gate. Compile using list runs, heavy calls and a global horizon. `learner.identify` returns the formula only. |
| `local.learn(n, ask)` | Exact search using disjoint sets of at most four free coordinates. No numerical bound is needed. |
| `separated.learn(n, size, epsilon, ask)` | Learn hidden subformulas and use a final gate with one leaf per prime, or restart on a separated obstruction. |
| `combined.learn(n, size, epsilon, ask)` | Learn hidden subformulas or restart on a pair outside admissible modules. Both restart learners expose `trial(n, size, epsilon, ask, h, budget)` for fixed class and restart limits. |
| `pairs.learn(n, size, epsilon, ask)` | Resolve pairs exhibiting both AND and OR in restrictions. [samples.fit](samples.py) takes weighted uniform labeled examples for the read-once AND/OR case. |
| `flat.learn(n, size, epsilon, ask)` | Nonadaptive learner for **arbitrary** Boolean targets with approximate permutation symmetries. `flat.learn_monotone` uses exact classes and adaptive queries on increasing targets. Both respect the original size budget. |

[modules.py](modules.py) implements section comparisons, contraction and capped verification. [orbits.py](orbits.py) closes lists of actual primes under valid swaps and searches for uncovered count vectors. The separate [transversal routine](transversals.py) takes a clutter as integer masks and returns all its minimal hitting sets. [compiler.py](compiler.py) and [counts.py](counts.py) also retain earlier bounded-arity and single-pool experiments. [lifted.py](lifted.py) supplies the upper search and a simpler alternative that compiles a small list of failed terms directly. That alternative has exponential dependence on the exception budget. It is useful for comparing witness rules.

## Reproduction and resumption

```sh
python3 -B replay.py --only faces discovery guard block subset
python3 -B replay.py --only shadow shadow_extra joint joint_cycle interaction forgetting
python3 -B replay.py --only substitution rank_steps splits dominance
python3 -B replay.py
python3 -B replay_census.py
```

[replay.py](replay.py) maps each name to its generating command. It reads [recorded JSON Lines](evidence/) and compares each rerun byte for byte. Supply one or more names to `--only` to resume from any completed group. The full suite includes several exhaustive passes. The earlier reduction audit needs the neighboring [direct](../../direct/) and [log-depth](../../log-depth/) sources in the project checkout. It tests decreasing edges of the actual previous oracles.

Several generators support zero-based half-open ranges. For example, the following two calls partition the 7,581 five-variable tables in the same order as [verify.functions](verify.py).

```sh
python3 -B verify_rank_lifts.py --dimension 5 --start 0 --stop 2000
python3 -B verify_rank_lifts.py --dimension 5 --start 2000 --stop 7581
```

The [six-bit census](census.cpp) is independent of the oracle learners. It needs a C++17 compiler. Its optional bounds split the work by index of the low five-bit cofactor. Save each completed range separately and combine the saved reports. These commands use a fresh local scratch directory.

```sh
work=$(mktemp -d)
c++ -O3 -std=c++17 census.cpp -o "$work/census"
"$work/census" 0 100 > "$work/left.jsonl"
"$work/census" 100 7581 > "$work/right.jsonl"
python3 -B replay_census.py --from-parts "$work/left.jsonl" "$work/right.jsonl"
```

The [replay](replay_census.py) checks the smaller layers in each part, rejects gaps and overlaps, sums counts and takes the maximum of the excesses. The 64-bit truth table is sufficient for six variables. The empty and full functions use one leaf. The [seven-bit witness](verify_dominance.py) is verified by a separate Python recursion.

## A test with forgetting

Run this example from the same directory. The target is the ten-bit gate of [the paper](../restrictions.pdf). The algorithm receives no gate, graph or depth bound. A second test moves its variables into a cube of dimension 2,071.

```python
from shadow import learn
from trees import predict, summary
from verify_shadow import crossing

stats = {}
tree = learn(10, 22, crossing, stats=stats)
assert summary(tree) == (22, 6)
assert all(predict(tree, x) == crossing(x) for x in range(1024))
print(stats)
```

[interaction.py](interaction.py) also implements a comparison that retains the entire set of actual tests. [verify_forgetting.py](verify_forgetting.py) checks each one-level representative on the whole cube and samples fresh words at two levels. These checks distinguish exact identity, an empirical check on 100 variables and the general inductive proof. The optional `seed` of the randomized learner is for reproducible tests. Its success guarantee assumes independent uniform randomness.

## Sampling restricted inputs

The optional `sampler` argument of [faces.learn](faces.py) accepts a `Product` with dyadic coordinate means or a function of a fresh random generator returning `(fixed_mask, ones_mask)`. Each one must be fixed. The other fixed bits are zero. The learner completes all free coordinates uniformly. Choosing a sampler by earlier oracle calls is allowed. Each later draw must be independent conditional on that preprocessing. The arguments `tau` and `count` select the collection threshold and maximum number of masks, respectively. Only the set selection is biased. The final error check still uses the uniform distribution.

[The tests](verify_faces.py) compare direct face enumeration with the product identity, sample without enumerating all inputs in 18 dimensions, and assemble an ordinary tree. [The larger discovery test](evidence/discovery.jsonl) uses a randomly permuted partition of 388 bits. It tests selection of the product law alone. [The guard test](verify_guard.py) enumerates masks and all tree occurrences for three smaller instances. [The local loss test](verify_block.py) checks the rejection of a constant prediction. [The subset test](verify_subset.py) independently optimizes the six-bit and twelve-bit cases using positive prime lists and polynomial coefficients.

## Replaying the certificate experiments

The partial-list routines cache oracle answers and use a fresh ordinary node at each output occurrence. They can stop at the first depth whose *entire* unresolved mass fits the tolerance. Set `limit` to cap raw depth in `fractional.learn` or `partial_gates.learn`. For diagnostics only these two routines also accept `epsilon=0`. The polynomial running-time theorems for approximation require positive tolerance. In the composition learner `max_k` and `max_height` are optional limits on the trials. A successful trial certifies the output even if the unknown function has no formula of the indicated kind.

Here is a small instance with three disjoint majority gates and an OR.

```python
from fractions import Fraction
from partial_gates import learn
from trees import predict, summary

def ask(x):
    return int(any(((x >> shift) & 7).bit_count() >= 2 for shift in (0, 3, 6)))

tree = learn(9, 66, Fraction(1, 1024), ask, max_k=1)
print(summary(tree))
print(sum(predict(tree, x) != ask(x) for x in range(512)))
```

The tree has 66 leaves and zero disagreements. [sandwich.py](sandwich.py) checks single-position witnesses and finds common modules of the two bounding functions. [chain_cover.py](chain_cover.py) works on the original bits in each lifted term. [partial_gates.py](partial_gates.py) computes and charges the shared instructions before expanding them into an ordinary tree. The [finite checks](verify_partial_gates.py) include a direct enumeration of full-support witnessed sublists and a separate minimization of the costs of arbitrary interleaved partial trees.

In [incidence.py](incidence.py), use `epsilon=None` for exact learning with length-weighted exceptional terms. Here `limit` caps the deletion cost. A failure rules out this budget for the bounded pattern of Definition 3.1. It can happen even when a deletion of that cost leaves a chordal bipartite graph. Use `only_columns=True` to forbid exceptional terms, or `dual=True` to exchange the signed lists by duality. The code includes chordal recognition but does not implement the external general vertex-deletion theorem.

```sh
python3 -B replay.py --only fractional signed frequency
python3 -B replay.py --only partial partial_pairs partial_blocks
python3 -B replay.py --only incidence incidence_large incidence_stress selector
```

To split the five-bit census into independent ranges, run `python3 -B verify_fractional.py --dimension 5 --start 0 --stop 100` and continue with `--start 100` through the exclusive stop 7581. [verify_incidence.py](verify_incidence.py) and [verify_partial_gates.py](verify_partial_gates.py) use the same zero-based indices. Counts add over disjoint ranges and extrema take maxima. The default partial-composition census ends at four bits. The [frequency check](verify_frequency.py) works with exact ratios, rounding outwards to intervals in units of $10^{-8}$ only in the report. The [selector check](verify_selector.py) uses small set systems with the stated collision budgets. It compares two actual trees, the explicit padded rows and a direct simulation. These systems test the proof without imposing the asymptotic SAT parameters.

## Bounded occurrence at every gate

[Theorem 1.1](../bounded.pdf#page=2) · [Illustrated guide](../bounded/) · [Implementation](bounded.py) · [Proof coverage](../lean/README.md#bounded-occurrence-at-every-gate)

Every membership query gives one answer about the whole target. Run the following in this directory. Five groups of three vote by majority. Two neighboring yes groups suffice. Computing every majority separately would give a tree with at most $6^5=7776$ leaves.

```python
from fractions import Fraction
from bounded import learn
from trees import predict, leaves

def ask(word):
    votes = [(word >> (3*j) & 7).bit_count() >= 2 for j in range(5)]
    return int(any(a and b for a, b in zip(votes, votes[1:])))

info = {}
tree = learn(15, 7776, Fraction(1, 16), ask, stats=info)
assert info["queries"] == 2556
assert (info["leaves"], info["depth"]) == (700, 11)
assert sum(1 for _ in leaves(tree)) == 700
assert sum(predict(tree, x) != ask(x) for x in range(32768)) == 1216
```

The [learner](bounded.py) calls [list recovery](guards.py), tries both orientations and the symmetry option, and chooses the least certified fee at each gate. It never takes a reference tree or a rank as input. The [outer loop](paired.py) doubles the horizon. [Physical replay and output](guards.py) use separate child occurrences and count interrupted histories. Uniform error is bounded by `info["error"]`. An interrupted prefix has consumed the trial budget. A long run can count as one symmetry move while consuming several actual bits.

**Which algorithm to use.** The full result here is `bounded.learn`. [stages.py](stages.py) also contains an earlier version for testing the weighted search on its own. [verify_stage_tree.py](verify_stage_tree.py) tests that version. The smaller ratio option in the full search competes with the proved choice. Every offered plan must still pass replay and the final mass test. The work cap is per occurrence search. The symmetry strategy has its own state bound. Outside the theorem's hypotheses total time can grow exponentially.

```sh
python3 -B replay.py --only bounded_example bounded_replay bounded_demo bounded_pins bounded_runs
python3 -B replay.py --only bounded_marks bounded_choices bounded_mixed bounded_scan
python3 -B replay.py --only bounded_greedy bounded_candidates bounded_scales
python3 -B replay.py --only bounded_groups bounded_six bounded_charges bounded_erased bounded_stage_tree
python3 -B replay.py --only bounded_tables bounded_stages
node ../bounded/check.cjs
```

The last Python command is the slow pair of full censuses. To resume part of one, run `python3 -B verify_bounded.py tables --dimension 5 --start 0 --stop 500`. Use consecutive half-open intervals ending at 7,581. Add numeric fields except `n` and `start`, retaining the first start. For the other census use `verify_stages.py`. All shorter dimensions together contain 199 functions, including constants.

[The demonstration](probe_demo.py) writes one JSON line per setting. `units` counts off, on and unfinished mass in 1,024 equal parts. The local policy first tests z and z′, checks the long rows on two zeros, then tries the chosen pair. A direct evaluation handles the other cases. Both pairs are on in the highlighted inputs, so switching the order changes no input. The full threshold is 288. The smaller width four is solely a teaching example. The [independent JavaScript check](../bounded/check.cjs) replays all 1,024 reply sequences at every setting. These are local experiments. The five-group example above runs the entire learner.

## Accounting for failed tests

[Paper](../paired.pdf) · [Algorithm](paired.py) · [Twelve-vote example](../paired/) · [Formal coverage](../lean/README.md#accounting-for-failed-tests)

Run with Python 3.10 or later from this directory. Each query is an integer whose set bits give the one positions of the input. The answer must be zero or one. The input below has four hidden three-vote majorities and a leaf bound of 126. Each majority has three exits per answer. Testing the second group first leaves either of two rules with 21 leaves, so six copies give the bound. The learner receives no groups or prices.

```python
from fractions import Fraction
from paired import learn
from trees import predict, leaves

def ask(word):
    a, b, c, d = ((word >> (3*j) & 7).bit_count() >= 2 for j in range(4))
    return int(a and b or b and c or c and d)

info = {}
tree = learn(12, 126, Fraction(1, 32), ask, stats=info)
assert info["queries"] == 462
assert (info["leaves"], info["depth"]) == (110, 8)
assert sum(1 for _ in leaves(tree)) == 110
assert sum(predict(tree, x) != ask(x) for x in range(4096)) == 128
```

Use a positive leaf bound and an error allowance strictly between zero and one. Each internal node of the returned ordinary tree has a singleton bit mask and two separate children. A leaf is an integer. `stats` is optional. The reported `error` is an upper bound on the fraction of wrong labels. The stopping test counts all deep positive leaves and all interruptions. The [guide](../paired/) links the exact tree arrays used for the demonstration.

The basic scan and the version using prices are offered with the same child programs. Each position in a priced scan must pass the check, including positions beyond the first observed zero. The algorithm does not need the comparison rank. It can run for exponential time outside the guarantees of Theorems 1.1, 5.3 and 9.1.

```sh
python3 -B skipped_demo.py --summary
python3 -B replay.py --only paired_skip paired_stop paired_cap paired_demo
python3 -B replay.py --only paired_prefix paired_overlap paired_fees
python3 -B replay.py --only paired_games paired_votes paired_stars paired_lifts
python3 -B replay.py --only paired_tables reuse
```

The full census has 15,560 returned trees. Resume any half-open range of the five-bit truth tables by changing the two endpoints in `python3 -B verify_paired.py tables --dimension 5 --start 0 --stop 500`. The five-bit indices run from 0 to 7,580. The [weighted verifier](verify_weighted_play.py) compares the subset recursion with explicit smaller truth tables. The [scan verifier](verify_price_scan.py) exercises cases where the zero used for comparison occurs after the actual failed test. The graph experiments use prescribed logical fees. The twelve-vote experiment uses the actual query learner and checks all raw words.

## Nested bounded-occurrence gates

[Paper](../guards.pdf) · [Learner](alternatives.py) · [Shared routines](guards.py) · [Try the six switches](https://nazeeh111.github.io/research/decision-tree-learning/guards/)

Run from this directory with Python 3.10 or later. A query takes a mask of the one positions and returns a bit. In this example $X$ and $Y$ each look at five switches in a line. A pair of adjacent ones turns that test on. The target accepts $bX$, $zXY$ or $cY$, with $b,z,c$ in the three lowest positions. Both larger tests appear twice. Neither the rows nor the groups are passed to the learner.

```python
from fractions import Fraction
from alternatives import learn
from trees import predict

def pair(word):
    word &= 31
    return bool(word & (word >> 1))

def ask(word):
    X, Y = pair(word >> 3), pair(word >> 8)
    return int(bool(X and word & 1 or X and Y and word & 2 or Y and word & 4))

info, choices = {}, []
tree = learn(13, 156, Fraction(15, 32), ask, stats=info, trace=choices)
assert info["preliminary_success"] and info["preliminary_leaves"] == 156
assert (info["queries"], info["leaves"], info["depth"]) == (565, 14, 4)
assert choices[-1][4] == 271
assert sum(predict(tree, x) != ask(x) for x in range(8192)) == 2455
```

The initial exact greedy tree is a witness for the size bound. The final learner chose all five marks with a charge of 14 against 22 for the opposite orientation. Here 271 is the mask $1+2+4+8+256$, using the lowest bit of each child as its name. Each optional `trace` entry records the horizon, region mask, winning method, orientation, marks, nonchain child indices and candidate charges before taking the minimum. The `repeated` and `helpers` counters include proposed alternatives. Only the trace identifies the winner at a given node.

[Theorem 1.2](../guards.pdf#page=3) requires a disjoint formula of increasing gates. At each occurrence gate use minimal one-sets or minimal zero-sets. A slot belongs to at most $\Delta$ sets on the chosen side. Group rows by their marked positions. Every group with any marks needs a mark appearing in that group alone. A path has at most $h$ steps into unmarked children of occurrence gates. At symmetry gates up to $c$ classes of interchangeable slots are allowed and no step is charged. For fixed $\Delta,h$ and logarithmic $c$ the entire algorithm is polynomial, including writing the output. The learner needs none of these parameters. It can take exponential time without these conditions.

`recover` finds two lists of minimal certificates, using the class search or a subset table for private rows. `mark` tries the required slots at a trial cost and `complete` looks for entire columns partitioning each block. `finish` chooses the alternatives of a round before testing them. `profile` counts every completed and interrupted path. `write` allocates new nodes at both branches of a raw query, including visits to a shared continuation. No probability cutoff for a single subproblem is used.

```sh
python3 -B replay.py --only alternative_local alternative_choices alternative_covers alternative_markings
python3 -B replay.py --only guard_choices guard_paths guard_votes guard_demo guard_replay guard_prices guard_orders guard_scores
python3 -B replay.py --only alternative_tables guard_tables reuse
python3 -B verify_alternatives.py tables --dimension 5 --start 0 --stop 250
python3 -B verify_guards.py census --dimension 5 --start 250 --stop 500
```

For either census, resume by dimension and half-open index range. The [mark tests](verify_alternatives.py) include a forced local strategy on two majorities, a separate end-to-end choice with positive child indices, and a check that the second cover keeps earlier one answers. The [guard test](verify_guard_scan.py) uses the actual threshold with 1,025 pairs. The [price test](verify_gate_cost.py) independently solves the minimax problem. The [record checks](verify_group_orders.py) test small instances of all three list procedures. The [score check](verify_scoring.py) recomputes both replies for a 92-bit example and compares all 91 orders. The asymptotic proof in [Section 10](../guards.pdf#page=28) concerns complete initial lists, not the behavior of a growing partial cache.

## Learning from changing edges

[Paper](../transcripts.pdf) · [Python implementation](pair_votes.py) · [Switch demonstration](https://nazeeh111.github.io/research/decision-tree-learning/transcripts/)

The learner asks for the label of an integer mask. The lowest bit is $a$. In this example the answer is one whenever $bcd$, $ace$ or $de$ are all one. A correct tree can use eight leaves. The new rule first asks about $c$, which requires nine. Here $1/64$ is smaller than the probability of a single word.

```python
from fractions import Fraction
from pair_votes import learn
from trees import predict

def ask(x):
    return int(any(x & row == row for row in (14, 21, 24)))

info = {}
tree = learn(5, 8, Fraction(1, 64), ask, stats=info)
assert tree.bit == 4 and info["leaves"] == 9
assert info["queries"] == 38 and info["restarts"] == 6
assert all(predict(tree, x) == ask(x) for x in range(32))
```

The two lists are frozen for a single attempt. A shared cache grows throughout the run. A pair of opposite rows meeting in a single position is a record. The order counts how many different meeting positions a group must have. The score is the coefficient of that order in the product of the linear factors in [Section 3](../transcripts.pdf#page=5). The code tests every free bit and chooses the smallest child score, breaking ties by position and then answer. It computes the exact unresolved mass before accepting a tree. The optional `limit` is a cap on the total attempted depth. Returning `None` signals exhaustion of that cap. Asking for zero tolerance is an exact test mode outside the approximate time guarantee.

With `minimal=True` the learner also discards records whose projected rows are no longer minimal. If a terminal check fails, `lift` shrinks each endpoint in reverse path order after the free positions. The resulting prime survives every earlier minimality check. Both modes use at most $(n+1)s$ genuine membership queries. No hidden polynomials, extra positions or order parameters are supplied. The polynomial-time hypotheses and the distinction between the learner and a rule starting with all records are in [the paper](../transcripts.pdf#page=2).

Run here with Python 3.10 or later. Separate a long census by dimension and half-open index range. The whole reports are compared byte for byte.

```sh
python3 -B replay.py --only pair_votes pair_counts transcript_examples localization clipping
python3 -B replay.py --only shared_tests tribe_votes minimal_structure minimal_votes occurrence
python3 -B verify_pair_votes.py --dimension 5 --start 0 --stop 250
python3 -B verify_minimal_votes.py --dimension 5 --start 250 --stop 500
python3 -B verify_occurrence.py --dimension 5 --start 0 --stop 250
python3 -B pair_demo.py
```

The [demo exporter](pair_demo.py) recomputes the 96 display settings with Python integers. [The unfiltered tests](verify_tribe_votes.py) keep duplicate projections explicit. [The repair tests](verify_minimal_votes.py) check every function through five bits and use selected pin orders for the separate lifting exercise. [The occurrence check](verify_occurrence.py) also reproduces a case with zero, three and seven leaves on three attempts. The cost of an individual tree cannot replace the sum across attempts.

## Comparing small rules

[Paper](../markers.pdf) · [Interactive six-switch tree](https://nazeeh111.github.io/research/decision-tree-learning/markers/) · [Implementation](markers.py)

The low three positions are data $x,y,z$. The other three are controls $A,B,C$. The learner gets none of these names. It gets the number of bits, an upper bound on the exact leaf count and a function accepting one integer word. Read the three controls and then at most one data bit to see why the example admits a tree with eleven leaves.

```python
from markers import learn
from trees import predict
from verify_markers import lamp

log = {}
tree = learn(6, 11, lamp, log, ordered=True)
assert tree.bit == 8                  # mask of A
assert log["queries"] == 40
assert log["leaves"] == 13 and log["depth"] == 4
assert all(predict(tree, x) == lamp(x) for x in range(64))
```

For an arbitrary increasing target of the stated size, omit all options to get an exact tree. The time guarantee needs the additional structure of the paper. No value of $\epsilon$ is needed. Supply `bounds=(k,w,a)` to try only one budget. That call can return `None` off promise. Here $k$ is the number of controls allowed, $w$ bounds a data group and $a$ bounds intersections between distinct groups. The [more general sufficient condition](../markers.pdf#page=4) also works. For `ordered=True` at $w=1,a=0$ the search uses the first three relevant names when available on a node satisfying the current budget. A wrong guess may leave too little budget to guarantee the order. Every selected position still has a changing edge.

To compare the actual trees with the browser version, run `python3 -B marker_demo.py` and pass the resulting JSON file to `node tools/check-markers.cjs` in the portfolio repository. This tests 36 orders and all 2,304 paths. The browser recomputes the successful trial. It does not need a live oracle.

```sh
python3 -B replay.py --only marker_census marker_budgets marker_pins marker_examples marker_votes
python3 -B replay.py --only marker_layers marker_pairs marker_graphs marker_moments marker_target
python3 -B verify_markers.py census --bits 5 --start 0 --stop 250
python3 -B verify_marker_targets.py layers --first 2 --stop 33
```

Ranges are half open. Continue the five-bit census at 250 through the exclusive endpoint 7581. Continue the control-weight check at 33 through 65. Separate ranges give additive counts. The first program tests ordinary trees, local pin checks, false guesses and adversarial conflicts. The second checks the [target constructions](marker_targets.py) including arithmetic on layers, graph terms and inverse weights. Its data argument is a callable on zero-based data names. This permits testing chosen inputs on very large implicit pools without allocating the whole cube.

## Hidden addresses and pivot orders

The [paper](../pivots.pdf) starts with a lamp controlled by seven switches. The three low bits form an address. With one of them on, the lamp needs both a shared bit and a private one. With one off, either the shared bit or the indicated private bit suffices. The learner never receives these roles. [Run the five-bit comparison in a browser](https://nazeeh111.github.io/research/decision-tree-learning/pivots/).

```sh
python3 -B - <<'PY'
from addresses import learn
from trees import predict, summary
from verify_addresses_exact import switch
from verify_pivot_order import pairs, code
from pivot_order import truth, best_order, output

log = {}
lamp = learn(7, 26, switch, log)
assert all(predict(lamp, x) == switch(x) for x in range(128))
print(summary(lamp), log["queries"], log["root"])

table = truth(5, pairs)
size, order = best_order(5, table, 0)
for policy in ["free", "pivot"]:
    t = output(table, order, policy=policy)
    assert all(predict(t, x) == pairs(x) for x in range(32))
    print(policy, summary(t)[0], code(t))
PY
```

The lamp run prints `(26, 5) 56 7`. The first pair is the number of leaves and depth, followed by the number of distinct membership queries and the first group mask. Mask 7 means bits zero through two. The other two lines give ten leaves and eleven. Each string records a test followed by its zero and one subtrees, using digits at leaves.

* [addresses.py](addresses.py) searches by increasing total budget, trying larger table widths first. It checks small rules by their whole truth tables. False guesses are safe because both children of every test must succeed and every terminal table is verified. A group that fails on one child is counted once as a failed action. The [time proof](../pivots.pdf#page=7) counts all failed choices. The source caches every oracle word, including those used to minimize a certificate. Its polynomial query cap does not by itself imply polynomial time.
* [pivot_order.py](pivot_order.py) uses a binary search on a rising chain in `decisive`. The generator `walk` yields the tested singleton mask, the hypothetical word just before the change, and the bit read on the real input. The other routines compare exact and approximate trees on tiny truth tables. The chosen order is fixed before any actual input bits are read. The optimizer minimizes leaves and then mistakes within the allowed number of wrong words.
* [The independent recurrence](verify_pivot_order.py) minimizes wrong words for each leaf allowance on the original cube. It checks all error allowances on every distinct relabeling through five bits, and checks an unrestricted representative of each orbit. For the five-bit example, `python3 -B verify_pivot_order.py browser` prints all 2,057 minimizing trees as JSON. In the portfolio repository pass that output file to `node tools/check-pivots.cjs FILE` to compare every tree. The Node test also checks paths, leaves, virtual changes and input mass without the file.

Reproduce the thirteen reports in independent groups.

```sh
python3 -B replay.py --only address_examples address_cover address_force address_windows
python3 -B replay.py --only address_tables
python3 -B replay.py --only pivot_example pivot_census pivot_walks
python3 -B replay.py --only pivot_labels pivot_colors pivot_layouts pivot_moments pivot_bounds
```

For a shorter run use `python3 -B verify_addresses_exact.py census --bits 5 --start 0 --stop 100` and resume from 100. The 7,581 rows are numbered from zero. Endpoints are excluded at the right. Add the count fields on contiguous disjoint intervals and compare to the [last row](evidence/address_tables.jsonl). The command `python3 -B verify_pivot_order.py census --bits 5` repeats just the largest order comparison. [Window checks](verify_windows.py) treat a majority as one bit for the local tables and compute the layer estimates by integer counts at seven values of $q$. [Hierarchy checks](verify_pivot_bounds.py) separate the walk records, signed differences, uniform residues, field graphs, conditional means and logarithmic size estimates. These are finite checks.

## One board and two questions

The lowest bit chooses a question. At zero ask whether some row is full. At one ask whether every column contains a mark. The other nine bits are the board in row order.

```python
from fractions import Fraction
from orientations import learn
from trees import predict, summary

def board(x):
    marks = x >> 1
    if x & 1:
        return int(all(marks & (73 << j) for j in range(3)))
    return int(any((marks >> (3*i)) & 7 == 7 for i in range(3)))

stats = {}
tree = learn(10, 80, Fraction(1, 8), board, stats)
wrong = sum(predict(tree, x) != board(x) for x in range(1024))
print(summary(tree), stats["queries"], stats["cutoffs"], wrong)
```

The output is `(44, 6) 324 16 128`. The tree has 44 leaves at depth at most six. It used 324 different membership queries. The 16 early stops are already included in the 44 leaves. The last number is the count of wrong answers, including the diagonal with the switch high. The seventh test fixes that input. Use `Fraction(1, 2048)` for the exact 80-leaf tree.

The [module](orientations.py) exports three learners. Each uses the same oracle convention. No control names, partition, price bound or pair parameter is supplied.

* `learn_flat(n, size, ask, stats=None)` returns an exact tree. With $k$ admissible global controls at $t$, its time is $2^{O(k(1+\log t))}\operatorname{poly}(n,s)$.
* `learn(n, size, epsilon, ask, stats=None)` pays for all the groups that could be needed together at each stage. [Theorem 9.1](../orientations.pdf#page=15) gives the depth bound.
* `learn_local(n, size, epsilon, ask, stats=None)` compares several ways to read controls, including early checks for a single expensive child. [Theorem 10.1](../orientations.pdf#page=19) gives a sufficient condition at each gate.

Set the keyword `shortcut=False` to start with incomplete lists and bypass the preliminary greedy tree. All three methods query the real function at gaps. The rare test uses a control that is high only once in $2^{30}$ settings. Its [record](evidence/orientation_layers.jsonl) gives separate errors and masses for the two settings.

```sh
python3 -B replay.py --only orientation_boards orientation_profile orientation_shapes orientation_costs orientation_long orientation_layers orientation_width orientation_tables
python3 -B replay_orientations.py
```

For a resumable five-bit check run `python3 -B verify_orientations.py --bits 5 --start 0 --stop 100` and continue from 100, stopping at 7,581. Intervals include the first row and exclude the last. [The independent C++17 enumeration](orientation_census.cpp) combines all pairs of pure slices rather than iterating over every Boolean table. To split the final dimension, use consecutive ranges of the 7,422 possible lower slices.

```sh
work=$(mktemp -d)
c++ -O3 -std=c++17 orientation_census.cpp -o "$work/mixed-seven"
"$work/mixed-seven" 0 3000 > "$work/first.jsonl"
"$work/mixed-seven" 3000 7422 > "$work/second.jsonl"
python3 -B replay_orientations.py --from-parts "$work/first.jsonl" "$work/second.jsonl"
```

The checker rejects a gap, duplicate, out-of-order range or changed total. These computations check the stated dimensions. The argument at arbitrary order is in the [paper](../orientations.pdf).

## Learning nested matroid gates

Here is the four-bit rule used at each level of the [tower](../matroid.pdf#page=21). Return 1 if one of the pairs AB, BC, AD is on. In a longer tower the bit C comes from the next copy of the rule. The last C is a single bit.

```python
from fractions import Fraction
from matroid_local import learn
from trees import predict, summary

def rule(word):
    a, b, d, c = (word >> i & 1 for i in range(4))
    return (a & b) | (b & c) | (a & d)

report = {}
tree = learn(4, 6, Fraction(1, 32), rule, report)
assert all(predict(tree, x) == rule(x) for x in range(16))
print(summary(tree), report["queries"], report["width"])
```

With 12 levels the input has 37 bits. [The test](verify_matroid_local.py) calls the discovery and compilation phases separately. It checks the least and greatest word reaching each of 50 leaves. Monotonicity fixes the label throughout each leaf. Their disjoint volumes sum to $2^{37}$. The [saved run](evidence/matroid_tower.jsonl) used 346 oracle calls before checking the output.

Choose an entry point by what you know about the function. No partition, control positions, orientation or matroid representation is needed.

* [matroid.learn_flat](matroid.py) takes `n, size, ask, stats=None` and gives an exact ordinary tree. With $k$ raw controls leaving dependence tests in one common orientation, the time is $2^{O(k)}\operatorname{poly}(n,s)$. The output has at most $(n+1)2^ks$ leaves.
* [matroid.learn](matroid.py) takes `n, size, epsilon, ask, stats=None`. It minimizes a recursive control cost and computes a depth profile. Every time a child is invoked, each of its possible exits counts separately. An unfinished path at the chosen cutoff returns zero.
* [matroid_local.learn](matroid_local.py) has the same arguments. It tries increasing control budgets at each gate. A special check can put one child last after inspecting the bits that permit it to matter. [Theorem 6.2](../matroid.pdf#page=18) bounds the time. The measured ``width`` is the successful search limit, not a promise about the target.

To reproduce the nine reports, run the following groups independently. The last command checks a 19-bit function with a majority on 13 bits. It is a longer run.

```sh
python3 -B replay.py --only matroid_pricing matroid_controls matroid_figures
python3 -B replay.py --only matroid_guards matroid_tower matroid_examples
python3 -B replay.py --only matroid_local matroid_census
python3 -B replay.py --only matroid_decisive
```

For a smaller part of either census run ``python3 -B verify_matroid.py census --bits 5 --start 0 --stop 100`` or ``python3 -B verify_matroid_local.py small --bits 5 --start 0 --stop 100``. Start the next interval at 100. The end is excluded. A full five-bit pass ends at 7581.

[The price test](verify_matroid_price.py) minimizes cherries over the possible orders of individual raw probes. A cherry is a test whose two children are leaves. [The control test](verify_matroid_controls.py) compares weighted costs, forces recovery from incomplete lists, and checks both orientations and rare positive inputs. [The figure test](verify_matroid_figures.py) derives the cycle masks and expands all exit depths independently of the learner. [The local tests](verify_matroid_local.py) include a case where a failed check of one bit leaves an earlier group undetermined unless its tests are consecutive. In the [19-bit case](evidence/matroid_decisive.jsonl) the winning plan uses the preliminary check. The test exhausts all 524,288 inputs.

Counters prefixed by ``discovery_`` belong to recovery. The tree checks and calls to the target made by the verifier are separate from the learner's ``queries``. The measured ``fee`` bounds the number of wrong predictions of the next bit along a path. It is different from the final label error.

## Checking lookahead

Run from this directory with Python 3.10 or later.

```sh
python3 -B replay.py --only lookahead_census lookahead_schedules lookahead_streams lookahead_figures
python3 -B replay.py --only address_columns address_switching address_spectral address_addresses
```

[The four-switch figure](../lookahead.pdf#page=2) uses bits $a,b,c,d$ in that order, starting at the lowest bit. Its truth table as an integer is 63688. Bit $x$ of that integer gives the answer on input $x$. The [figure checker](verify_figures.py) reads the nodes and edges in the LaTeX, routes all 16 inputs through each tree and checks that every shown test is optimal at the indicated horizon. It also checks the 32 points of the stopping curve and all entries of the four-bit address diagram.

[Exact lookahead](verify_lookahead.py) compares all allowed first tests recursively on every increasing table through five bits. The cost counts every child occurrence. For entropy it compares rational products, so a numerical approximation cannot break a tie. In each row of [the census](evidence/lookahead_census.jsonl), ``gaps`` maps the horizon to four counts. They count strict excess leaves for the quadratic score, for negative entropy, for both, and for both with neither permitting an optimal root. ``examples`` records the table integer, positive primes, minimum leaf count and best first tests, then the best costs with their allowed root lists.

[The second program](verify_addresses.py) checks the two ways to count rows under pins, exact Fourier calculations and the effect of an adverse answer on local switch lists. Its last command supplies the existing selector learner with a 15-bit oracle, leaf bound 2,048 and error request 1/4. The learner discovers its own partition. Its 236-leaf tree has depth 11 and agrees on all 32,768 inputs. This test uses a small instance of the addressing rule. It is separate from the asymptotic construction.

## Learning from groups of bits

In this example the hidden function accepts when one of four groups has all three bits set. No groups are given to either learner. Run this from the code directory.

```python
from fractions import Fraction
from trees import predict, summary
import frequent
import prime_components

def ask(x):
    return int(any(((x >> j) & 7) == 7 for j in (0, 3, 6, 9)))

for algorithm in (prime_components, frequent):
    info = {}
    tree = algorithm.learn(12, 121, Fraction(1, 7), ask, stats=info)
    errors = sum(predict(tree, x) != ask(x) for x in range(4096))
    print(algorithm.__name__, info["queries"], summary(tree), errors)
```

The tuple gives leaf count and maximum depth. The independent check of all 4,096 words happens after learning. It contributes no training labels.

```text
prime_components 240 (121, 12) 0
frequent 4096 (121, 12) 0
```

In an AND of three bits the first zero settles the answer. It might arrive at the first, second or third test. All three exits need their own copies of the next group's tree. The numbers of copies of the four groups are 1, 3, 9 and 27. Together these give 40 accepting leaves, plus 81 leaves at which all four groups fail.

**Choosing a routine.** Use [prime_components.py](prime_components.py) for the exact adaptive learner. It asks at most $(n+1)s$ questions, even when the work to find good tests is expensive. The optional integer argument ``cap`` limits the sum of the graph budgets. It can be larger than the dimension. It is safe to omit. The choice ``signs=(1,)`` restricts the search to the positive primes, and ``signs=(0,)`` uses the negative ones. The default tries both.

[frequent.py](frequent.py) implements the fixed-query theorem. For this entry point take ``n >= 1``. A returned tree may use more than the supplied ``size``. The reference program stores the transcript, so first call ``frequent.sample_bound(n, size, epsilon)`` for the method name and a query upper bound. The theorem has large fixed exponents. The table method often uses the entire cube, and some bounds exceed both practical memory and Python sequence limits. The upper bound can be checked without allocating that list. If the sample itself exceeds Python’s maximum container length, the implementation raises `OverflowError` before constructing the list or querying the oracle. Smaller lists can still exceed available memory. The end-layer shortcut in [Section 6](../interleaving.pdf#page=11) reduces the count on the example ``(63, 6, Fraction(1, 2))`` to 83,456. The same dimension with a bound of one leaf uses two queries. For tolerances given as exact fractions the cost also includes reading that fraction.

**Using the graph algorithm by itself.** A graph here has one integer neighbor mask per vertex. A deletion set is a mask too. This path has six vertices numbered from zero.

```python
from fractions import Fraction
import integrity as vi

path = vi.graph(6, [(j, j+1) for j in range(5)])
cut, level = vi.find(path, slack=Fraction(1, 2))
print(cut.bit_count(), vi.evaluate(path, cut), level)
```

The first call prints `1 3 3`. The three numbers are the number removed, largest component order left, and sum of the trial budgets. The last is at most the optimum in the default deterministic mode. ``vi.solve(path, budget=1, order=3, slack=Fraction(1, 2))`` instead holds the number removed to one and allows components of order at most four. With ``randomized=True`` the solver can report failure on a feasible input. Independent fair bits give failure probability at most $\exp(-a)$ with ``confidence=a``. Every returned mask is checked. The seeded and deliberately unlucky tests in [verify_integrity.py](verify_integrity.py) are for reproducibility.

### Reproduce the checks

```sh
python3 -B replay.py --only integrity_cases integrity_graph integrity_cover integrity_thin
python3 -B replay.py --only integrity_learn integrity_serial
python3 -B replay.py --only frequent_learn frequent_estimates frequent_product frequent_cut frequent_cases
python3 -B replay.py --only frequent_races_13 frequent_races_149 frequent_races_1093
python3 -B replay.py --only sample_limit layers layers_cases
```

The truth-table and graph searches accept a dimension and half-open ranges. For example, ``python3 -B verify_integrity.py learn --only 5 --start 0 --stop 100`` runs the first 100 five-bit truth tables. Continue with ``--start 100``. The graph solver's very large deterministic thinning threshold is justified in the proof. Small-scale tests exercise the same thinning procedure with reduced thresholds and check the returned marks against all regions. Some deliberately tight experimental thresholds give failure. The [event comparison](verify_frequent.py) uses exact counts of negative inputs and optimizes over all interleavings on the selected small examples. It tests the proof technique in cases where a local approximation may make mistakes.

## Exact selectors

A group of 32 bits can be all zero, all one or mixed. Only in the mixed case does this rule need the last bit. The small comparison tree first reads that bit, then uses AND or OR of the other 32. Its two copies have 33 leaves apiece. Here is the same problem with only membership access and the bound 66.

```python
from fractions import Fraction
from selector_exact import learn
from trees import leaves

mask = (1 << 32) - 1

def ask(x):
    return int(x & mask == mask or (x > mask and x & mask != 0))

info = {}
t = learn(33, 66, Fraction(1, 100), ask, info)
for used, high, label in leaves(t):
    assert ask(high) == label == ask(high | (((1 << 33) - 1) ^ used))
print(info)
```

The [recorded run](evidence/selector_endpoints.jsonl) found 33 minimal rows of each sign. In the compiled control plan `raw=32` and `width=1`. Both possible residual scans appear in the six states visited. The output has 126 leaves. The cost of copying the last bit into different paths is included. Monotonicity lets the two corners certify the label of a whole leaf.

[The learner](selector_exact.py) recovers the lists, chooses whole control groups, minimizes the expanded cost for that choice, then writes a fresh copy at each occurrence. The search is exponential in the maximum minimum cost of a cover at a canonical gate, as defined in [Definition 3.1](../selectors.pdf#page=6). The `discovery` statistic records the largest provisional price used while finding the lists. The `width` statistic is the final parameter. The learner can spend exponential time even on functions with quadratic-size trees.

```sh
python3 -B replay.py --only selector_exact_0 selector_exact_1 selector_exact_2 selector_exact_3 selector_exact_4 selector_exact_5 selector_exact_nests
python3 -B replay.py --only selector_prices selector_transient selector_endpoints selector_weighted
python3 -B replay.py --only activation_direct activation_deferred activation_geometry activation_project activation_words
python3 -B verify_selector_exact.py census --n 5 --start 0 --stop 100
python3 -B verify_selector_groups.py weighted --start 0 --stop 1
```

The last two commands run half-open slices. [The exact census](verify_selector_exact.py) compares whole-unit covers and raw optima. [The regression tests](verify_selector_groups.py) distinguish a partial pair supplied directly from a full learning trace. On the permuted dual the learner groups masks 8 and 64 on its first pass. The target separates words 13 and 69. The uncovered word 5 starts the second pass. In the weighted report `model` checks the exchange argument for general name arrays. `production` calls the actual optimizer with monotone arrays and one, two or three distinct AND children.

[The projection program](activation_projection.py) constructs the test lists and runs the phases of [Lemma 5.1](../selectors.pdf#page=13). [The board routines](pointer_boards.py) compare decoding with the two-sided definition and edit untouched cells. The [tests](verify_activation_projection.py) use small boards for direct checks, then separate integer estimates for the sizes in the proof. The Boolean table tests use exhaustive projection as a reference. The board tests use specific controls, including invalid encodings.

## Weighted hitting sets

The [learner](histories.py) takes the four ordinary inputs and fixed algorithm constants. It recovers both prime lists, then tries to recognize groups whose programs can be reused. In the [paper](../histories.pdf#page=2), `cap` is $r$ and `levels` is $h$. A gate can have many data slots. Each setting of its controls must leave at most $r$ of them relevant. At one level the unmarked children and controls may be read-once increasing formulas. A marked data child can call the same level again if the function on all marked slots is pure after fixing the others. Pure means a constant, AND or OR. Every increasing function of at most two relevant slots is pure. The algorithm needs no control set or marks.

The following 15-bit example puts two copies of the threshold gate from [Proposition 9.2](../histories.pdf#page=23) above a literal. Each copy uses four $x$ bits followed by $d,a,b$. The least-label rule using all relevant controls gives 950 leaves. The new learner gives 39. The two answers agree on all 32,768 words.

```sh
python3 -B - <<'PY'
from fractions import Fraction
from histories import learn
from trees import predict, summary
from verify_priority import evaluate, costly

def target(x):
    return evaluate(4, 2, x)

stats = {}
tree = learn(15, 72, Fraction(1, 512), target, stats, cap=2)
other = costly(4, 2)
assert summary(tree) == (39, 10) and summary(other) == (950, 15)
assert all(predict(tree, x) == predict(other, x) == target(x) for x in range(32768))
print(stats['queries'], stats['cutoffs'])
PY
```

The default `cap=3, levels=1` permits a triple of arbitrary low inputs. Increasing `levels` allows earlier formulas as controls and unmarked data. The proof fixes both constants. `histories.recover(n, size, ask, cap=3)` returns the lists in negative, positive order. `histories.compile_lists(pair, size, epsilon, cap=3, levels=1)` works on complete lists without a new query. The compiler uses a bound on $4$ times the number of prediction mistakes minus the number of raw probes, including prefixes that end during a call. The output writer expands each occurrence. In `stats`, `preliminary` includes one initial record per generated search. The [record tests](verify_records.py) distinguish initial records from genuine extensions and inspect which weak groups the returned root uses.

```sh
python3 -B replay.py --only histories_cases histories_rare priority records
python3 -B replay.py --only histories_selection histories_weights experiments experiments_local
python3 -B replay.py --only histories
python3 -B verify_histories.py --only 5 --start 3000 --stop 3200
```

The last command runs a half-open range of the five-variable sweep. The independent [experiment simulator](verify_experiments.py) checks both gap and identity conclusions on every compatible completion. It gives the comparison tree artificial prices and uses no private information from the learner. The [priority test](verify_priority.py) builds the two small trees directly. For the large parameters it checks the probability estimates by rational arithmetic without enumerating trees of exponential size.

## Locating gate inputs

In this example the four low bits are controls. At weight two they select a pair from the six higher bits. Complementary addresses select the same pair, once for AND and once for OR. Otherwise the answer is constant. Testing all controls and then the chosen pair takes at most $10+6\cdot3=28$ leaves.

```python
from fractions import Fraction
from sections import learn
from trees import predict, summary

def oracle(x):
    control = x & 15
    if control.bit_count() != 2:
        return int(control.bit_count() > 2)
    j = (3, 5, 6, 9, 10, 12).index(control)
    pair = (x >> (4 + 2*min(j, 5-j))) & 3
    return int(pair == 3 if control & 1 else pair != 0)

stats = {}
tree = learn(10, 28, Fraction(1, 4), oracle, stats)
errors = sum(predict(tree, x) != oracle(x) for x in range(1024))
print(summary(tree), errors, stats["queries"], stats["compile_width"])
```

The result is `(26, 6) 0 336 16`. The tree has 26 distinct leaves, depth six and zero errors on all 1,024 inputs. For the same labels the earlier [cover learner](slot_search.py) uses first successful recovery and compilation budgets of 128. With [sections.py](sections.py) both are 16. The budget counts a search parameter. It does not measure elapsed time or the number of queries.

The default `cap=2` permits arbitrary pairs. A separate option at each gate allows longer conjunctions or longer disjunctions with one common connective. For `cap=3` the program also tries arbitrary remaining functions on at most three data inputs, using a sparsity condition for the time bound. For larger caps it checks the full coefficient of every nonconstant restriction on the relevant coordinates. The [paper](../sections.pdf#page=3) defines the hypotheses with `cap` equal to $r$ and `density` equal to $k$. These are fixed algorithm constants. `sections.recover(n, size, ask, cap=2)` returns both lists, negative first. `sections.compile_lists(pair, size, epsilon, cap=2)` needs no oracle.

```sh
python3 -B replay.py --only sections_cases sections_wide mixed_cases mixed_local
python3 -B replay.py --only sections_weights sections_cross mixed_graphs mixed_six
python3 -B replay.py --only mixed_coefficients mixed_coefficients_five mixed_gap
python3 -B replay.py --only sections sections_triples
```

[verify_sections.py](verify_sections.py) checks complete lists, the membership interface, the chosen plan and every separately written leaf. A trial can build many candidate programs. The `executed_` fields come from following the returned plan. [verify_mixed.py](verify_mixed.py) includes a graph requiring successive weight deductions, a gate that adds all six data slots to its controls, and a small-horizon test of interrupted requests. Use `--only 5 --start 0 --stop 500` on the first script to resume by table index. For the second script `--graphs --only 6 --start 32400` covers the last 368 six-vertex graph masks. The local allowance test uses deliberately short horizons to check the implementation and makes no accuracy claim at those horizons.

## Searching gate inputs

Consider two rows with two control bits each. If a row is empty, answer zero. Otherwise a full row forces one. With exactly one selected bit in each row, look up the corresponding data bit. The oracle below places three bits that must sometimes be read together in the last three positions. A tree can read the four control bits and split four of its 16 leaves once more, so 20 leaves suffice.

```python
from fractions import Fraction
from slot_search import learn
from trees import predict, summary

def query(x):
    u = (x & 1)+((x >> 4) & 2)
    v = ((x >> 1) & 1)+((x >> 5) & 2)
    if not u or not v:
        return 0
    if 3 in (u, v):
        return 1
    i = (7, 2, 3, 4)[2*(u-1)+v-1]
    return (x >> i) & 1

for ranked in (True, False):
    info = {}
    t = learn(8, 20, Fraction(1, 4), query, info, ranked_only=ranked)
    errors = sum(predict(t, x) != query(x) for x in range(256))
    print(ranked, info['recovery_width'], summary(t), errors)
```

The two runs print

```text
True 128 (16, 5) 0
False 16 (16, 5) 0
```

The budget counts retained sets per cardinality in the ranking step. With the cover search enabled it also limits the number of configurations of the selected controls. It is separate from the number of output leaves. The [paper, Proposition 6.2](../subsets.pdf#page=16) proves a superpolynomial budget lower bound on a family with equal prices. A cover using few controls suffices for that family.

[The price search](verify_slot_search.py) checks exact prime discovery, path prices for partial problems, subsets with equal products, failed splits, and early stops inside a child request. [The cover tests](verify_controls.py) independently enumerate modules and compute optimal partitions into chains. They also compare weighted covers with exhaustive search and check four nested selectors.

```sh
python3 -B replay.py --only slots slots_five slots_cases slots_partial slots_tables
python3 -B replay.py --only controls controls_five controls_weights controls_examples
python3 -B verify_slot_search.py --only 5 --start 0 --stop 100
python3 -B verify_controls.py --only 5 --start 0 --stop 100
```

Resume either sweep at the first untested index, with exclusive final stop 7581 at five bits. Add counts across disjoint ranges. Take the maximum of `max_passes` and, in the first sweep, `max_table`. Other statistics, including the fields beginning with `largest_`, sum per-instance values. The largest subset computation can still require exponential space on unrestricted gates.

## Learning hidden counts

Here the three actual groups are interlaced, two different thresholds matter in the same group, and one input bit is irrelevant. Run this from the code directory.

```python
from count_classes import learn
from trees import predict, summary

# Three hidden groups of four, plus a bit that does not affect the answer.
def query(x):
    u, v, w = ((x & mask).bit_count() for mask in (585, 1170, 2340))
    return int((u >= 2 and v >= 3) or (u >= 3 and v >= 2) or (u >= 2 and w >= 2))

stats = {}
tree = learn(13, 4096, query, stats)
print(summary(tree), stats['largest_table'])
print(sum(predict(tree, x) != query(x) for x in range(1 << 13)))
```

The result is `(828, 12) 16` followed by `0`. There are 828 actual leaves at maximum depth 12. The largest planning table stored 16 assignments. All 8,192 inputs were tested. Each candidate is expanded and its leaves checked by adverse completion. A mismatch supplies a new global prime.

```sh
python3 -B replay.py --only classes_count classes_five classes_cases merging cliques
python3 -B verify_count_classes.py --only 5 --start 0 --stop 300
python3 -B verify_merge.py --start 8 --through 12
```

The count census records and checks every rejected candidate as well as the accepted one. The 14-bit selector in the fixtures has two six-bit data groups and two controls. It rejects 11 logical choices and returns a 105-leaf tree. A 72-leaf comparison can read the controls first and then at most one data threshold.

For the count census, use disjoint half-open index ranges and continue with the first untested index. The five-bit endpoint is 7581. Add totals except for `max_passes` and `max_table`, which take maxima. The cumulative fields `classes`, `max_classes` and `largest_table` in a census sum the corresponding per-run statistics. The [merger test](verify_merge.py) resumes by size with inclusive endpoints. The [gate check](verify_cliques.py) evaluates the compact prefix certificates, computes independent minimax depths, and checks both corners of each physical leaf, all interactions of the eight logical bits and the first selector delay.

## Scope of experiments

The [verification record](../verification.md) explains which runs were exhaustive and which supplied the structure. In particular the 804-bit substitution test supplies an outer tree and a conjunction. The 260-bit class learner tests start from membership queries alone. The whole-cube option in the bias-based routines is used when it is cheaper than the explicit ensemble. These implementations prioritize reproducible proofs of concept. Worst-case running times and memory footprints can be large.
