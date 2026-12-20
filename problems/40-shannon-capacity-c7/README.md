# Shannon capacity of the seven-cycle

**Investigation paused after a strict lower bound, 20 December 2026.** The exact capacity remains open. [Result, verification and remaining obstacles](PAUSED.md)

```math
3.258852129545237 < \Theta(C_7)
\le \frac{7\cos(\pi/7)}{1+\cos(\pi/7)}
< 3.317667207394095392733208298072381372 .
```

[Paper](matching/main.pdf) · [LaTeX](matching/main.tex) · [Source bundle with data](matching/arxiv.tar.gz) · [Proof and checks](matching/) · [Preceding paper](marks/main.pdf) · [Attribution](NOTICE.md)

The [new construction](matching/) raises [Mira’s threshold](https://github.com/Mira-Cult/math/tree/44be71fb362c08654b3280fdbece605ba0db4583/notes/combinatorics/shannon-capacity) by $0.000002722276703651109851905043$ and [Tiruviluamala’s second threshold](#december-comparisons) by $0.0000027214302134$. A child in a tree of codes writes parts of its word in places at its parent. The [stationary construction](marks/trees.tex) reached $3.258850165564$ with the first place. The [next step](https://github.com/nazeeh111/open-mathematics/tree/2dbc72fe72f431d347897fce7f77af1ce68d4137/problems/40-shannon-capacity-c7/matching) used second places one batch later. Assigning requests by physical slot and providing two pools of places per width gave [$3.258850451860$](https://github.com/nazeeh111/open-mathematics/tree/7681ab9a0fd9be6d22d02e5e2c314e0019016aba/problems/40-shannon-capacity-c7/matching).

A block can now offer places to children and request places from its parent. Some entries can use private coordinates at the child. The [alignment proof](matching/construction.tex) explains why a common slot has common coordinates in the two assignments being compared. The [integer calculation](matching/bilateral.py) and [separate computation](audit/bilateral.py) verify all 36 type balances and the 295 gain inequalities of [the last plan of Theorem 10.3](matching/offers-plan.json). A [third program](audit/spread.py) counts 5,851,822 positive alternatives by expanding each block. The [first two-sided schedule](matching/both-plan.json) gave $3.258851288707$. [Revising the policies](matching/tuned-plan.json) gave $3.258851323302$ and [choosing the offers](matching/select-plan.json) gave $3.258851396575$. [Using private partners inside two internal codes](matching/reassign.tex) raised this to $3.258851873685$. The [revised four-entry codes](matching/quartets.tex) permit a free last entry in one product and use different five-letter sets with the same sizes. Retuning the assignments and probabilities gave $3.258852000221$.

The [specialized tables](matching/refinement.tex) let two uses of one five-letter set make different substitutions. At one occurrence we gain 36 words of the desired role without changing the size of the code. Using the same substitution everywhere would lose a necessary separation. Changing the trees and their product lists raises the threshold by a further $0.000000020230$ to $3.258852020451$.

The [two-slot construction](matching/coupled.tex) writes one joint word in two slots. One of the slots used to be free in some rows. The location of the whole word is fixed even when a comparison can see only the first role. This gives $3.258852084906$ with 33 groups of four rows. Using a parent place in four additional groups and changing the other requests permits 46 groups in all, giving [$3.258852122977$](https://github.com/nazeeh111/open-mathematics/tree/e732ca6090cc2e771a8338b19a94504f43d4bfeb/problems/40-shannon-capacity-c7/matching). [Changing five lists](matching/revised-plan.json) gives $3.258852123322$. Adding a second supply position in twelve rows gives $3.258852124626$. The [order test](audit/reassignments.py) finds six lost comparisons if the new slots are sorted by physical position. The [search](matching/README.md#search) resumes from saved rounds.

The [split-pool proof](matching/partition.tex) keeps the same words at each width and varies which requests share a pool. With [38 pools](matching/partition-plan.json) this gives $3.258852126518$. Reassigning requests and removing three pools gives [35 pools](matching/consolidated-plan.json) and $3.258852127116$. A supply position is assigned to a pool before its role is revealed by the child. The proof checks that both assignments in a comparison use the same schedule entry. Within each pool the numbers of requested and supplied positions agree for each role.

[Refitting ordinary requests](matching/refit-plan.json) improves this to $3.25885212785586$. [Changing the partners of group 43](matching/reroute-plan.json) raises it to $3.25885212789638$. The next plan [uses 44 pools](matching/refined-plan.json). Requests are grouped by how often they use each of two roles. Supply instructions can split across pools, with a common choice for the two rows being compared. Theorem 11.5 gives $3.25885212821363$, an increase of $0.00000000109763$ over the [previous 35-pool result](https://github.com/nazeeh111/open-mathematics/tree/11dff7b64e90638f1beb25f64570cadcf636c9c1/problems/40-shannon-capacity-c7/matching).

[Theorem 11.6](matching/partition.tex) gives $3.25885212822841$. The [search](matching/share_search.py) changes the same distribution at every occurrence of a policy. Three request policies then coincide. The [new 44-pool plan](matching/shared-plan.json) improves the previous threshold by $0.00000000001478$ and the [first 35-pool threshold](matching/consolidated-plan.json) by $0.00000000111241$.

[Theorem 11.7](matching/partition.tex) gives $3.258852128230299$. Each copy uses a fair bit to coordinate the two sides. This can make a favorable pair of instructions more likely. The bit belongs to the schedule for the entire code. For a fixed schedule every accepted assignment has only one possible bit at each copy, so the count includes no duplicate words. The [two conditional distributions](matching/phased-plan.json) improve the preceding bound by $0.000000000001889$.

[Theorem 12.1](matching/recombined.tex) gives $3.258852129543642 < \Theta(C_7)$. With the same 44 pools, fitting the common-bit schedule to [Rethna Pulikkoonattu’s product codes](audit/pulikkoonattu.md) first gives [$3.258852129259142$](matching/augmented-plan.json). The [new plan](matching/recombined-plan.json) then changes the product choices at nodes 171 and 191, adds 21 nodes and redirects 20 outputs. The proof checks each union and all 207 output comparisons after the changes. These two steps improve the common-bit threshold by $0.000000001313343$ in total.

[Theorem 13.1](matching/biased.tex) gives $3.258852129544913 < \Theta(C_7)$. The [two-phase plan](matching/biased-plan.json) puts probability $0.510355184922410$ on the first of the two phases and adds 23 instructions at eleven policies. The local products and all physical addresses stay fixed. For example, left row 324 can offer pool 32 and right row 236 can request the list $(6,8,40)$. They cannot do so together in a single copy. Multiplying the two marginal probabilities would give that pair positive weight. The [search](matching/lottery_search.py) fits the phase probability together with the conditional distributions.

[Theorem 14.1](matching/profiles.tex) gives a second way to describe the choice of instructions. A table fixes every instruction in one copy. For the same local geometry one can attain the maximum of the entropy test with at most 89 tables, one more than the number of balances. [Proposition 14.2](matching/profiles.tex) expresses the maximum in terms of prices. This concerns the matching construction alone. Changing to a smaller set of tables can change the finite length.

[Theorem 15.1](matching/mixture.tex) uses one of four phases for both sides of a copy. It retains the local codes and menus of Theorem 13.1. The increase is $0.000000000000324$ over that threshold and $0.00000000376837137$ over [Rethna Pulikkoonattu’s second threshold](audit/pulikkoonattu.md). The [explicit plan](matching/mixture-plan.json) and [verification commands](matching/README.md#four-phases) reproduce the result without a numerical search.

[Section 16](matching/phasecost.tex) isolates the cost of generating these particular instructions. Before agreement tests, omit the phase from both arrays. To reproduce the support of $m$ independent copies as a mixture of product laws across the two sides requires exactly $4^m$ components. For approximation in total variation with vanishing error, the rate lies strictly between $1.954491835$ and $1.954491838$ bits per copy. Neither claim rules out a different distribution giving a larger capacity bound.

For the strongest plan the [weighted sums](matching/partition.py), [direct enumeration](audit/partition.py), [polynomial calculation](audit/multiplicity.py) and [independent review calculation](audit/four_phases.py) agree on 88 exact balances and 800 gain tests. There are 39,837,111 alternatives, including 1,918,092 with a repeated request type. Counting a repeated type only once breaks 24 balances. Each of the [90 reductions](matching/mixture-cuts.json) fits the available mass with its ordered supply and full multiset of demands.

The [finite proof](matching/count.tex) accounts for all 2,100 coordinates per copy, including private intervals. With the data of Theorem 15.1, equations (7) and (13) give a finite length $d$ and the proof gives $M=\lfloor t^d\rfloor+1$ separated words for $t=3.258852129545237$. After identical partial choices the remaining ordered positions coincide. At the first differing choice two specified letters separate in a common coordinate, and every continuation retains those letters. For each earlier size $K$ in dimension $e$ the comparison uses $M^e>K^d$. The 23 explicit counts include [18 earlier witnesses](marks/comparisons.json) and [Liu's count](data/liu.json) at length 700, the [heterogeneous constructions](audit/earlier-powers.md) at lengths 500 and 680, and 367 and 134,753 at lengths 5 and 10. A finite-power gain alone need not raise a capacity lower bound.

The all-powers upper bound is [Lovász’s](https://doi.org/10.1109/TIT.1979.1055985). The width of the interval is less than $0.058815077848858392733208298072381372$. The [paper on Hermitian matrix pencils](pencils/) rules out an improvement by one family of recursive inertia bounds.

The [four-phase Lean 4 replay](lean/Matching.md#four-phases) starts from the retained table. It checks [915 arithmetic statements](lean/mixture-audit.json) with no axiom dependencies and 25 further statements through the specified length. [FourPhases.lean](lean/FourPhases.lean) handles selection, normalization, rounding and the event matrix. The proof that the concrete alternatives realize this table and satisfy the local alignment, routing and schedule-count hypotheses remains in the paper. The strongest [unconditional lower bound in Lean](lean/) here is $3.258844060341716166798882686746053264$. The upper comparison in Lean applies in every dimension.

There is a specific obstruction to extending this calculation to offers on both sides. A comparison can require a left supply witness while the right mark is present in only one of the two rows. Then the occupied places can disagree before the first matching step. Sections 3 and 18 explain why the certified scheme restricts all offers to the left. Balanced counts alone cannot validate the proposed extension.

The marked constructions have written proofs and exact executable checks. [Lean](lean/Matching.md) checks [354 arithmetic statements](lean/offers-audit.json) for the final calculation in Theorem 10.3, starting at the expanded table. It also checks [840 arithmetic statements](lean/shared-audit.json) for the 44 pools in Theorem 11.6 and [the unequal phase weights](lean/WeightedPhase.lean). The [local checks for Theorems 12.1, 13.1 and 15.1](lean/recombined-contacts.json) cover 423 declarations, including all 207 output comparisons, 99 applications of the role and counting theorem and 99 evaluations of the output profiles for the recombined products. [Coupled.lean](lean/Coupled.lean) proves the grouped comparison under common placement and verifies the role partition. The [alignment proof in Lean](lean/Alignment.lean) assumes deterministic routing and local comparison rules. [Realization.lean](lean/Realization.lean) proves the conversion at the requested length given the schedule, local hypotheses and weight bounds. [Ledger.lean](lean/Ledger.lean) and [Depth.lean](lean/Depth.lean) combine the batch estimates and bound the losses for the larger numbers of pools. The numerical construction and the count of assignments are proved in the paper. The [end-to-end Lean proof](lean/) covers the recurrence below and the classical upper comparison.

## Review of the split pools

Two independent Codex reviews checked the separation argument and rebuilt the numerical data for Section 11. The first found a threshold label in Theorem 10.3 that changed with the abstract. It now remains fixed at $3.258852124626$ on page 38. The second recovered the same retained tables and length residues for both plans. The [multiplicity program](audit/multiplicity.py) and [row 1036 example](matching/README.md) preserve the independent tests. The local review records after resolution are `9a77bf1ee4224f3210b4170a3c7d1d451aca3095d82dd6f4cc8a49e980f22708` and `48421e87afe7fc5ba7aa74fcc54e96b925bd5433d0698d8d1f6d8cf941aed1d7`. The reviews covered the stated constructions. The exact capacity and a complete Lean proof of the new construction remain open.

A third independent Codex review reconstructed the raw inputs, the permitted placements and the integer arithmetic for Theorems 11.4 and 11.5. It checked the length residues and errors from dropping multiplicities for all five plans. The review supplied a [local example](audit/partner.py) for the new grouped request and prompted explicit instructions on its parent demand and on selecting each version. The local review record after these changes is `efd8e855487448815ddcb6fc7f437471218da85997cfce37dd132a0ce9abe9bc`. The remaining proof tasks include the realization of the schedule in Lean and a stronger all-powers upper bound.

The independent review of Theorem 11.6 reconstructed all 725 retained masses and 63,800 demand entries. It also verified the mass available for each simultaneous demand directly from the product inputs. Individual demand totals alone would be insufficient. The [verification guide](matching/README.md#verification) gives the tightest such comparison. The local review record is `9663977da634d3d157fd8f2cf6a011156a827224da806a38091f572490820be6`. All these reviews are internal. The next steps include constructing the concrete scheduling data in Lean and pursuing a stronger all-powers upper bound.

A fresh internal review of Theorem 11.7 reconstructed all the retained masses, the 61,688 demand entries and the 12,875,466 comparisons per side. Its [two-step example](audit/phase_examples.py) tests the matching count with a bit on every copy, including empty ones. Pairing terms across different phases would add 35,981,476 spurious alternatives. The verified local review record is `86c5e92cef4240f67d6309822461536fa2fd6b759cbffbdddbf3c8909480b41f`. The [Lean proofs for the common bit](lean/Phases.lean) include the empty case. The application of the schedule to the physical words still uses the paper.

A fresh independent Codex review accepted [Theorem 12.1](matching/recombined.tex) and both finite comparisons after the first review was interrupted. The new review reconstructed both retained tables, including all 61,688 demand cells in each. The [additional examples](audit/product_examples.py) test the reason for the second factor at node 171 and the first differing coordinate in the continuation of node 202. Separate direct and polynomial computations produced the same 14,827,904 bytes for the stronger plan. The local review record is `bdc06c6aab591e0da19d1623672b26f4cfc5b5434346e499d520b05098e17ca3`. The separate replay of the external proof files is reported below.

A fresh Codex review accepted the [unequal phase rule](matching/biased.tex), [support bound and price formula](matching/profiles.tex). It independently checked 1,120 internal product tests, all 207 output comparisons and the witnesses for each side. It reconstructed all 69,520 demand entries. Counting repeated requests by inclusion–exclusion gave the same 1,769,912 choices as the direct enumeration. The review relied on the earlier seed and side codes and did not repeat the full Cartesian traversal. The [additional checks](audit/table_examples.py) adapt its conditioning, matching and price examples. After an intentional stop and restart, our full traversal agreed with the separate reconstruction in all 15,993,570 bytes. The local review record is `51cceff812ae16f423f7fb450200e77530896063d05d58fe4271864e011df951`. These are internal checks. External peer review remains open.

A separate Codex reviewer accepted [Theorem 15.1](matching/mixture.tex), [Proposition 16.1 and Theorem 16.2](matching/phasecost.tex). The reviewer rebuilt the physical tables, checked 47,878,005 pairs in the width-nine code, 1,120 internal products and 207 output tests, and checked 12,875,466 required comparisons per side. The reconstruction agrees on all 800 retained masses and 70,400 demands, the smallest gain, both length residues and the entropy interval. It relies on the earlier finite witness of Theorem 13.1 for the strict comparison. The [portable reconstruction](audit/four_phases.py) uses only public inputs. The original local review record is `c392042fc46500d11a80e01166a2e11519dd1f5562863ba80270fc6211af58ba`. This was an internal review. The full schedule and its words are defined by finite choices and induction.

## December comparisons

Rethna Pulikkoonattu's [higher threshold](https://github.com/geekymode/shannon_capacity_graph_c7/tree/8e9446aa274c273e123cf8eac1af0bf78192bd04/matching-9a) and [two changed queries](https://github.com/geekymode/shannon_capacity_graph_c7/tree/9bcb02390c2ca937592cdd9e6fb9f618d8f09c8c/matching-coupled-9a) give $3.2588521256608499$ and $3.25885212577686563$ for the earlier 18-pool matching construction. The [replay](audit/pulikkoonattu.md) regenerates both integer proof files byte for byte from four pinned JSON inputs. The separate local geometry and expansion calculations give the same 295 gains and 36 balances in each case. The common-bit result of Theorem 11.7 predates the use of either certificate here. Theorem 12.1 exceeds the second threshold by $0.00000000376677637$ and gives strict integer comparisons against both realizations. Theorem 13.1 increases the margin over the second to $0.00000000376804737$. Theorem 15.1 raises this margin to $0.00000000376837137$.

| Witness | Strict lower bound | Integer lower estimate for $10^{35}\mathcal E$ |
|---|---:|---:|
| [Devin Wright, two width-eight replacements](https://github.com/d3lefts/d3lefts/blob/5af85ce04219e68f5b7cadf3f8e3546dce21c153/research/optimization-constants/2026-12-17/replays-h/9a.zip) | 3.258849407268554 | 140615129871738137750821 |
| [Nakul Tiruviluamala, 821 slot edits](https://github.com/theslyprofessor/c7-shannon-capacity-c9a/tree/8c3d9778e2ace149828f429f8b56c2635d6d86a9) | 3.258849407268566138 | 16655968296126615060 |
| [Nakul Tiruviluamala, revised trees and lists](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2) | 3.2588494081150236 | 2510970940338628868160 |

The [new replay](audit/december.py) checks all the numerical data using the local marked geometry and two computations of the allocation. The [pinned inputs](audit/december.json) can be downloaded separately. From the problem directory run `python3 -IB audit/december.py .work/donors --fetch`, omitting `--fetch` for an offline replay. The same command works in `anc` inside the matching archive. It executes no external verifier. For the separate run of Tiruviluamala’s own v2 checker the five data files absent from its directory came from the pinned first version and matched each required hash.

The table uses the [finite realization](marks/counting.tex) for each threshold $r$, with the common multiple taken over that test’s rational choices. For its $K=\lfloor r^e\rfloor+1$ and $e\ge100$, we have $t^e-r^e\ge100\cdot3^{99}(t-r)>1$ at $t=3.258852129545237$. Thus $K<t^e$ and $M>t^d$ imply $M^e>K^d$. The [latest Du data](https://github.com/math-optimization-problems/c9a-shannon-capacity-c7/tree/9094aa7458e4204f431032444358efefb14e436b/lower-bound-lean) agree with all nine modules used in the [earlier mathematical reconstruction](audit/du.py) after removing introductory documentation and normalizing whitespace.

## A sufficient condition for a strict upper bound

[Paper](energy/main.pdf) · [LaTeX](energy/main.tex) · [Source archive](energy/arxiv.tar.gz) · [Checks and formal coverage](energy/)

The [entropy criterion](energy/) reduces a strict upper improvement to one hypothesis at one fixed parameter. Along any unbounded sequence of powers it suffices to find logarithmically near-minimal energies for which the entropy excess per coordinate has positive upper limit. There is no assumption on curvature. The paper proves necessary exponential concentration under equality and sharpness of the uniform entropy orders and tail constants on the five-cycle. The entropy premise for $C_7$ remains open.

## Recursive constructions with explicit finite counts

The strongest [fully formalized recurrence](lean/Acceptance.lean) gives
```math
3.258844060341716166798882686746053264<\nu\le\Theta(C_7).
```
Its [626 products](data/forest.json) of partial words have 35 possible numbers of free letters. The [two](forest.py) [checks](audit/cubes.py) test all 1,566 internal comparisons and 195,625 pairs of final products. The recurrence fills the free positions in order and appends any remaining letters.

There is a sharp smaller bound for the [9,841 choices](data/catalogue.json) obtained by changing parts of the earlier tokens. Even allowing correlated selections across different numbers of blocks, the supremum in the [specified family](paper/refinement.tex) is $\mu$, with
$3.258843913533550607216248053975941481<\mu<3.258843913533550607216248053975941482$.
No finite member attains it. The [clique weights](data/prices.json) certify the converse by [interval elimination](audit/catalogue.py) and [exact polynomial substitution](audit/prices.py). The 626 products exceed $\mu$ by changing the decomposition itself. Both rates lie below the matching construction.

### First recurrence

The previous bound $3.258841489579493979977208186164590585<\lambda\le\Theta(C_7)$ uses [419 products of partial words](data/templates.json). A free position can carry part of a shorter code because every two different partial words already separate at a position fixed in both. Filling the free positions and appending the rest gives a recurrence with four nonzero coefficients. Its rate $\lambda$ is the unique positive solution of

```math
x^{350}=c_0+c_{40}x^{40}+c_{80}x^{80}+c_{175}x^{175}.
```

The root $\lambda$ is less than the endpoint displayed for this earlier construction plus $10^{-36}$.

There is a matching upper bound for a restricted family. Allow any independent selection from the [668 candidates](search/README.md#regenerate-the-two-short-families) under the specified separation test, with a separate selection and continuation at each step. The supremum within this family is exactly $\lambda$. No positive finite length attains it. A [pivot enumeration](audit/menus.py) and an [include/exclude enumeration](audit/split.py) check all 4,447 maximal independent sets counted across the 339 connected components.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Recurrence proof](paper/templates.tex) · [Source bundle with data and checkers](paper/arxiv.tar.gz) · [Lean 4](lean/) · [Verification](#verify-without-search) · [Replays](#replay-prior-work) · [Attribution](NOTICE.md)

## Finite codes

| Length | Rate strictly above | Exact cardinality |
| ---: | ---: | --- |
| 350 | 3.258840897299583177688301485614 | $J$ in [direct.json](data/direct.json) |
| 700 | 3.258840898517660345603387492651 | $Y^{\mathcal D}_{140}$ in [split.json](data/split.json) |
| 42,000 | 3.258843590831198261330967276650 | The 71,584-bit integer $Y^{\mathcal D}_{8400}$ in [split.json](data/split.json) |
| $10^{33}$ | 3.258844060341716166798882686746 | $F^{\mathcal D}_{2\cdot 10^{32}}$ by the [integer recurrence](forest.py) |

The rows in the table are finite-power gains. The [finite construction](finite.py) maximizes over four recurrences, with all earlier terms already fixed. At length 700 the [third](data/extended.json) and [fourth](data/split.json) versions give the same count. At length 42,000 the fourth is strictly larger. A [second program](audit/recurrence.py) reconstructs each count by distributing multiplicities backwards.

The first two families serve different purposes. The [413-product family](data/direct.json) gives the stronger direct filling at length 350. The 419-product family has the larger limiting rate. The indeterminate positions contribute no separation. All $85{,}078$ and $87{,}571$ pairs of products pass the separate six-column test, in addition to the checks within the constituent codes.

For the first recurrence let $F_n=367^n$ for $0\le n<70$, then set

```math
F_n=c_0F_{n-70}+c_{40}F_{n-62}+c_{80}F_{n-54}+c_{175}F_{n-35}.
```

The [growth lemma](lean/Growth.lean) certifies a strict finite comparison without expanding an integer of astronomical length. For every replayed competitor of size $K$ at length $e$, $J^e>K^{350}$, and $F_{2\cdot10^{32}}^{350}>J^{10^{33}}$. These comparisons use integer powers. The [interval calculation](bounds.py) uses outward integer rounding for very large powers and signs of a cubic for the ceiling.

## Earlier 700-coordinate construction

The [previous code](https://github.com/nazeeh111/open-mathematics/tree/a6ab401322e073913763bd6a2b3d62a3e61617ad/problems/40-shannon-capacity-c7) supplies the token dictionary. The root $\lambda$ improves its rate by more than $6.35381\cdot10^{-7}$. The [small search](search/templates.py) projects to six positions, adds [a list of candidate products](search/pool.json) and solves the resulting conflict graphs. Both selections can be regenerated without running the full exploratory search. The [underlying code](data/code.json.gz) and [its search history](search/) are included.

The 22,001 terminal products use a common layout. Their entries can choose different codes at lengths 15, 20, 25 and 30 according to the other nine entries. This earlier construction uses 39 position-specific versions in 46,056 places. It improves on the [published construction using entire components](https://github.com/nazeeh111/open-mathematics/tree/b33fc71904cfa8607cbfde4c169c6612af3f7bab/problems/40-shannon-capacity-c7) by more than $2.56788\cdot10^{-8}$ in rate. The improvement over the prior local 25-version witness is more than $4.26128\cdot10^{-10}$.

| Length-700 witness | Rate rounded down to 30 places |
| --- | --- |
| [Sparks X002, December 7](data/replays.json) | 3.258840746644975107662540776574 |
| [Kawane](data/wright.json) | 3.258840747759329015143042308943 |
| [Wright](data/wright.json) | 3.258840747759352572653472940016 |
| [Ahmed](data/replays.json) | 3.258840749111019675776102925275 |
| [Devin Liu](data/liu.json) | 3.258840752010055967251430604414 |
| [Casey-allard, cycle 23](data/comparison.json) | 3.258840754746108517194270523056 |
| [First project code](data/first.json) | 3.258840754810526494145134986341 |
| [Truth Mines, December 7](data/truth.json) | 3.258840763059353409471577589461 |
| [Truth Mines, cross-decomposition](data/truth.json) | 3.258840783182449645800016987965 |
| [Du](data/du.json) | 3.258840794799017805379187264594 |
| [Published whole-component selection](data/preceding.json) | 3.258840828519472217045278549235 |
| [25 versions](data/earlier.json.gz) | 3.258840853772239739537189551229 |
| [32 versions](data/placement.json.gz) | 3.258840853818474285442441601139 |
| [Initial 39 versions](data/initial39.json.gz) | 3.258840854197348457414627371460 |
| [39 versions, revised width five](data/verified.json) | **3.258840854198368095938177042064** |

Here $M$ denotes the [earlier 39-version count](data/verified.json), which satisfies $M^{700}>K^{700}$ for the earlier external counts $K$ in the table. The [reconstruction](preceding.py) recovers four earlier codes from their shared data, checks their SHA-256 digests and counts the words. The [interval calculation](bounds.py) uses integer powers for the rates and the signs of a cubic for the ceiling.

## Sharp bounds for a paired construction

[Paper](frames/main.pdf) · [LaTeX](frames/main.tex) · [Source archive](frames/arxiv.tar.gz) · [Two exhaustive checks](frames/)

A particular construction from three five-coordinate inputs has at most 134,753 words. This holds over all 3,136,589,568 isometric copies and completions of the specified core, even with separate auxiliary codes for the active edges. At maximum size, the outside count used in recursion is at most 27,512 in the stated coordinates. Both bounds are attained. Itty, Rosin, Carstensen and Reichman obtained the first count and Inan obtained both. The sharpness and classification here apply only to the family defined in the paper. The unrestricted tenth power remains open.

## Exact constraints on induced subgraphs

[Paper](windows/main.pdf) · [LaTeX](windows/main.tex) · [Source archive](windows/arxiv.tar.gz) · [Exact arithmetic](windows/)

In the nonnegative lifted theta relaxation, impose exact independent-set moments on every product of $k$ full cycles and $n-k$ edges. With $n=700$ and $k=121$ the optimum remains $\vartheta(C_7)^{700}$, even with the additional constraints for all induced subgraphs of fractional clique cover number at most 31. For $k\le 0.22 n$ the optimum still has $n$th root tending to $\vartheta(C_7)$. The result limits this method. It leaves the all-powers upper bound unchanged.

## Signed coordinate symmetries

[Paper](symmetry/main.pdf) · [LaTeX](symmetry/main.tex) · [Source archive](symmetry/arxiv.tar.gz) · [Two finite checks](symmetry/)

A linear independent set of dimension eight in the thirteenth power would give a rate above 3.311. We prove that such a code would have to admit only the identity and simultaneous negation as signed coordinate symmetries. Among linear codes of that length with any additional signed symmetry, the largest possible dimension is seven. The proof leaves the asymmetric case open.

## What can be obtained by rounding the 382-point orbit

The [appendix](paper/rounding.tex) gives a sharp bound for balanced rounding with arbitrary phases followed by deletion. The maximum is 362, or $362^k$ on products of $k$ independently chosen rounded images. For the particular translation of [Polak and Schrijver](https://arxiv.org/abs/1808.07438) it is 357. Their extension to 367 uses ten new words. This calculation restricts a way of producing codes. It gives no upper bound on unrestricted five-coordinate codes.

[A separate enumeration by the author](audit/orbit.cpp) uses the raw orbit and checks all 21,293,813,776 choices after normalizing one phase. It constructs full matchings in the 2,851,248 cases left by its local tests. A [separate calculation](audit/fixed.py) checks the witness and the fixed translation.

## A limitation of projection bounds

[Paper](trace-bound/main.pdf) · [LaTeX](trace-bound/main.tex) · [Source archive](trace-bound/arxiv.tar.gz)

For every real $p>0$ and every integer $d\ge1$, the Schatten projection bound satisfies
$\mathcal O_p(C_7^{\boxtimes d})=(7/2)^d$. This also covers the extension to $0<p<1$ for classical capacity. Consequently even grouping letters and changing the exponent cannot beat Lovász's bound on this graph. The [projection formulation](https://arxiv.org/abs/2612.15316) is due to Yinan Li, who credits Erald Cala with an independent trace-norm bound. The proof in the paper is uniform in matrix dimension. It gives $n/2$ for every cycle of length $n\ge6$ and every $p>0$.

## Translation-invariant inertia bounds

[Paper](inertia/main.pdf) · [LaTeX](inertia/main.tex) · [Source archive](inertia/arxiv.tar.gz) · [Two exact checks](inertia/)

For Hermitian weighted adjacency matrices whose entries depend only on the difference vector, let $I_d$ be the optimum inertia bound on $\alpha(C_7^{\boxtimes d})$. Then $I_d^{1/d}\to 5$. No permutation symmetry is assumed. The proof uses Ramsey's theorem and a finite set of exact integration rules. The two checkers verify these rules in different bases and cover all 5,040 orderings. This is a limitation of the method. With arbitrary weights an elementary clique cover already gives a limsup at most $7/2$.

## Hermitian matrix pencils on strong powers

[Paper](pencils/main.pdf) · [LaTeX](pencils/main.tex) · [Source archive](pencils/arxiv.tar.gz) · [Checks](pencils/)

For $H_j=H_{j-1}\otimes B_j+I\otimes A_j$ we determine the optimal rate of the inertia bound with a fixed leading matrix. [Theorem 1.3](pencils/main.tex) allows the leading matrix and the hollow increment to change at every step and terminal length. On the seven-cycle the optimum is 4 on single letters, even for varying unit-diagonal coefficients with arbitrarily large edge weights. Over fixed block sizes the infimum is $7/2$ per letter with fixed coefficients or the stated uniform norm bound. Both exceed Lovász’s bound. Unrestricted inertia bounds remain open.

## Tensor powers on constant-composition codes

[Paper](tensor/main.pdf) · [LaTeX](tensor/main.tex) · [Source archive](tensor/arxiv.tar.gz)

Consider tensors whose powers restrict to nonsingular diagonals on every code in which all words have the same symbol counts. The paper gives a finite test for this property. It proves that geometric rank is at least the Haemers minrank over the algebraic closure. The result extends [Mergen's clique-fitting bound](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.html) to this larger class. On the seven-cycle the optimal exponential rate is $7/2$ when one optimizes on each strong power or its largest composition class separately. For powers of a single admissible matrix on largest classes the optimum is $7/2^{6/7}$. Both values concern limits of the method.

## Translated autocorrelations

[Paper](autocorrelation/main.pdf) · [LaTeX](autocorrelation/main.tex) · [Source archive](autocorrelation/arxiv.tar.gz) · [Finite checks](autocorrelation/examples.py)

For a code $C$ let $D_C(z)=|C\cap(C+z)|/|C|$. Consider real kernels with $K(0)=1$ and $K*D_C\le 1$ for every code. The best estimate obtained by summing over translations has exponential rate $\vartheta(C_m)$ for every odd $m\ge5$, even when the kernel changes at every dimension. Requiring a fixed kernel to work under all tensor powers has a unique optimizer. In contrast, the best symmetric one-coordinate kernel fails already in the square. Run `python3 -IB autocorrelation/examples.py` for the examples.

For the seven-cycle the optimized real-valued bound at each finite power is strictly below $\vartheta(C_7)^n$. The exponential rate remains unchanged. The pointwise indicator version in [Stage 31, Option 3](https://github.com/Casey-allard/shannon/blob/505a9eada6deda52e936bcb56417f42c973ef955/research/stage31_nonconic_linear_pfr/STAGE31_EXACT_CAPACITY_REPORT.md#L187-L190) fails on the two-word code $\{-1,1\}$. [Stage 32, Theorem 32-3.1](https://github.com/Casey-allard/shannon/blob/60fc505e2825062e984d1f0efc022fc144a6b222/research/stage32_softtile_expander_nonlinear/beat1/BEAT1_T32_3_UNRESTRICTED_NONLINEAR.md#L31-L39) independently gives this example, the autocorrelation inequality and equality characterization. The subgroup case has $D_C=\mathbf1_C$.

## Rank rigidity in the third and fourth powers

[Paper](rigidity/main.pdf) · [LaTeX](rigidity/main.tex) · [Source archive](rigidity/arxiv.tar.gz) · [Cover checker](rigidity/cover.py)

Every rank-49 fitting matrix in dimension three determines an affine cover by binary cubes. Compatibility of its two-dimensional sections forces a new lower bound on minrank in dimension four. Over every field the fourth minrank lies between 175 and 189. Run `python3 -IB rigidity/cover.py` to check the upper endpoint. The exact fourth minrank in [Mergen’s second question](https://www.gokhanmergen.com/agentic-information-theory/papers/haemers-quantum-functional-barrier.pdf#page=15) remains open. This result limits a method of proof and leaves the Lovász ceiling unchanged.

## Verify without search

The [matching checks](matching/) cover the strongest bound. The following checks cover the earlier recursive construction and finite examples.


Run these commands in this directory using Python 3.11 or later. The certificate and its inputs are included.

```sh
python3 -B renewal.py
python3 -B interior.py
python3 -B forest.py
python3 -B check.py
python3 -IB audit/cliques.py
python3 -IB audit/catalogue.py
python3 -IB audit/prices.py
python3 -B finite.py
python3 -IB audit/recurrence.py
python3 -IB audit/menus.py
python3 -IB audit/split.py
python3 -B preceding.py
python3 -B bounds.py
python3 -B residual.py
python3 -B encode.py 0 1
python3 -B encode.py --short 0 1
python3 -B encode.py --blocks 140 0 1
python3 -B encode.py --finite 8400 0 1
python3 -B encode.py --forest 140 0 1
python3 -B encode.py --split 8400 0 1
mkdir -p .work
cc -O3 -std=c11 audit/allpairs.c -o .work/allpairs
python3 -IB audit/cubes.py .work/allpairs
c++ -O3 -std=c++20 rounding.cpp -o .work/rounding
.work/rounding
c++ -O3 -std=c++20 audit/orbit.cpp -o .work/orbit
.work/orbit
python3 -IB audit/fixed.py
```

[The first checker](verify.py) proves separation by cyclic bit shifts and intersects row masks. [The second](audit/cubes.py) uses the fact that two words are confusable precisely when their translates of the binary cube intersect. It scans every pair of rows in C and computes the counts by a different parity formula. The [random-access encoder](encode.py) accepts any integer from zero through $M-1$. The samples in [the controls](check.py) exercise the encoder. The exhaustive arguments below establish separation for the entire code.

## Formal statements

[Matching coverage](lean/Matching.md) includes [356 declarations](lean/inner-audit.json) for the internal codes, [358 declarations](lean/tuned-audit.json) on the schedule of Corollary 6.2, [392 declarations](lean/both-audit.json) on the first two-sided schedule and [333 declarations](lean/matching-audit.json) on the earlier two-pool schedule, with no axiom dependencies. [Pool.lean](lean/Pool.lean) verifies the matching probability and [Multinomial.lean](lean/Multinomial.lean) verifies the type estimates. The [interior batch inequality](lean/Matching.md#an-interior-batch-at-the-certified-prices) holds for every positive multiple of the total and every refinement of the row sums in Theorems 10.1 and 10.3. [The bounds on the losses](lean/Matching.md#leaves-spare-places-and-the-average-over-schedules) and [weighted averaging](lean/Across.lean) give the stated length and size from the aggregate estimate. The full scheduled tree and the derivation of the starting table remain outside the formal proof.

The [Lean 4 entry point](lean/Acceptance.lean) and [independently stated coefficients](lean/Layer.lean) fix the earlier recursive targets. The [audit](lean/acceptance-audit.json) records 444 project modules replayed with `leanchecker` and 45 axiom checks. The proof certifies the direct code, all three fixed recurrences, the finite witnesses at $10^{33}$, the strict lower cut at 36 decimal places, and the [classical all-powers upper comparison](lean/Upper.lean). It uses only the standard Lean principles listed in the [build instructions](lean/). The optimized $Y$ counts at 700 and 42,000 have separate executable checks.

The [32-version intermediate](lean/Placement.lean) passed 356 kernel replays and 13 axiom audits. The [smaller intermediate](data/checkpoint.json.gz) passed 107 replays and eleven axiom audits.

## How to read the certificate

Points in a factor are little-endian integers in base seven with five digits. Two symbols separate when their difference modulo seven lies in $\{2,3,4,5\}$. A row lists factors whose Cartesian product is taken in the given order. Within a product, different words differ in some independent factor. Between products, the checker exhibits a slot in which every pair of points separates. This rules out overlap and justifies addition of the product sizes.

The seven seed families are derived in `seed()`. In an ordinary binary product, label N describes an even number of seed letters A or D, with all remaining letters N. The union of A and D describes odd parity. This follows at each step from the five even and four odd terms in S2a. Reversing the two ports preserves these two classes.

**Coordinates matter.** In side books of widths three through nine each stored point $(a,b,c,d,e)$ emits $(a,2-c,e,b,2-d)$ modulo seven. This is an isometry, so the checker may test separation before the map. It must count parity after the map. Width two instead uses $(2-b,d,a,2-c,e)$ on each seed point before applying Inan's exchanges. The resulting 134,753 pairs are emitted directly.

For each emitted point record which of N and the union of A and D its closed neighborhood meets. Across a row combine possible parities by XOR. An outside word has no possible even parity. Thus it is separated from every ordinary N of the same width. Each book splits into an outside part of size $Q$ and its complement of size $J-Q$. They separate because the book is independent.

The [layout](data/rectangles.json.gz) selects the products, with [rules](data/rules.json) for ordinary operations. For a heterogeneous node with auxiliary source $x$, right operand $r$ and horizontal and vertical books $h,v$, replace the three ordinary rows of families by

```math
\begin{aligned}
N&=x_N r_N\sqcup h_{\rm out}r_D\sqcup v_{\rm out}r_A,\\
A&=x_A r_N\sqcup h_{\rm in}r_D,\\
D&=x_D r_N\sqcup v_{\rm in}r_A .
\end{aligned}
```

Juxtaposition denotes an ordered Cartesian product. An own book uses the left operand's A and D as outside and N as inside. The remaining families keep their ordinary expansions. The checkers recursively verify every required separation in each union through the children, with base cases at the seed sets, the two parts of the same book, and an outside part against a pure even family. No general correctness assumption about an optimizer is needed.

The seven variable books have 101, 120, 1,014, 8,031, 18,672, 19,875 and 22,405 rows. The four alternatives have 89, 126, 988 and 8,351 rows. There are 7,869 distinct factors, 87,151,337 within-factor point pairs and 690,926,181 side-row pairs. All 22,001 terminal products use widths $(40,80,55,40,80,55,175,40,80,55)$. The check covers 242,011,000 terminal pairs. The disjoint union contains $M$ words. Its existence implies the capacity lower bound by the definition of the supremum.

### Substitutions at individual occurrences

An occurrence can keep its original inside or outside part. The first kind of replacement uses the even and odd portions of $X^k$. Their respective sizes are $(367^k+277^k)/2$ and $(367^k-277^k)/2$. They are disjoint subsets of one independent code. A physical outside part is also separated from the even portion by its defining condition.

The certificate records 43 replacements as paths in the field `switches`. The [list](search/switches.json) uses a token index followed by row and column pairs. Descend through the ordered summands at that token. At the last component use the ordinary even part in place of an inside part or the ordinary odd part in place of an outside part. This changes only that path in that token, in every terminal use of the token. All the other paths through a shared expression keep their separate meanings.

Before these replacements the identical side books give a rate between $3.258840795535938242799773966346$ and that value plus $10^{-30}$. With exactly these 43 changes the rate lies strictly between $3.258840827669264950321601070159$ and the number greater by $10^{-30}$. The controls verify both brackets by integer powers.

The second kind of replacement changes which book supplies a part. The field `variants` lists 104 addresses for an alternative code of length 15 and 18 for an alternative of length 20. All addresses refer to the original expression. The inside or outside designation stays the same. The two cuts lose 2,048 and 2,084,864 words in total size respectively, yet add 46,976 and 39,486,400 outside words. The latter count has greater weight in the selected contexts. The inside and outside of each individual book separate. Two further alternatives of lengths 25 and 30 occur in the row-dependent versions below. They lose 1,416,904,704 and 801,656,004,608 words and gain 22,582,906,880 and 10,932,089,920,448 outside words respectively. The field `links` specifies four directed comparisons.

Each alternative code lies in the union of its original code and $X^k$. The inside part of the alternative therefore lies in the union of the old inside part and the ordinary even words. Both sets separate from the original outside part. The converse need not hold. The [controls](check.py) exhibit actual conflicting words for the reverse direction at widths three and four. The [first checker](verify.py) proves containment by counting intersections, and the [second checker](audit/cubes.py) checks the implication on all 8,989, 15,120, 1,001,832 and 67,066,881 pairs of products across the four pairs of books.

### Choosing the version for a particular row

Using the 43 ordinary and 122 alternative choices everywhere gives a rate between $3.258840828731223554563197773125$ and that value plus $10^{-30}$. The final change lets a token depend on which of the 22,001 products uses it. The first 25 versions affected 26,384 positions. Two more columns and a finer grouping of the length-175 entries give 32 versions affecting 28,300 positions. With the two longer alternatives there are 39 position-specific versions with 282 path instructions for 46,056 individual positions. Ignoring the column leaves 31 different token and change-list pairs.

Each `copies` record contains the original token number, a column, a complete list of substitutions, and the row numbers that use the new version. Rows are numbered from zero in parent order and then in template order. Make substitutions in the original token before any changes. Within this record an empty list restores the original expression. Each instruction gives the path followed by a label. A null label chooses the ordinary parity and a book name chooses its alternative. Only entries outside the records use the default substitutions.

Different positions in one product can change simultaneously. The final count includes all interactions and both verifiers check every pair of products. [The search](search/terminal.py) chooses positions by refining the grouping of rows that have to rely on a particular column for separation.

## What changed

[The first construction](https://github.com/nazeeh111/open-mathematics/tree/ccecae49628312830d3a8c348a45c8884de38b85/problems/40-shannon-capacity-c7) conditioned changes in one five-letter factor on several others. Here, products from two codes are combined after removing their intersection and splitting the parts that can conflict. A weighted cut selects compatible rows. For instance, mixing the length-15 code with its reversal in five-letter blocks increases $Q_3$ by 824 without changing $J_3$. At lengths 35 through 45 the two sources are refinements of Casey-allard cycles 22 and 23. A final acceptance test uses the exact 700-coordinate size. Each auxiliary book gives a smaller normalized rate, as checked by [integer exponentiation](bounds.py).

Reflecting the five coordinates of a single block by $(a,b,c,d,e)\mapsto(4-a,-b,4-c,-d,4-e)$ modulo seven gives another code. Even when it has fewer outside words, a cut combining it with the original can increase the outside count. For example, the first reflected cut in width three adds 6,396 outside words. The [residual alphabet check](residual.py) partitions the 104 points that avoid the neutral seed into 45 cliques. The 45 points of $A\cup D$ meet these cliques once each. This determines the capacity of that induced subgraph only.

A second cut in one column chooses a subset of the original and reflected points. Occurrences of the same factor can be changed together across many products, with an optional additional conditioning factor. The program computes the total number of words affected and tests conflicts using the unchanged columns. The two [ordered recipes](search/steps.json) for widths six and nine include both forms of this cut.

The [worked exchange](data/example.json.gz) contains the 582 decoded width-six rows of cycle 22 and the five conditioning sets of the paper's example. The file has its own factor numbering. The controls check all other rows against the changed part.

## Replay prior work

The [earlier-power replay](audit/earlier-powers.md) reconstructs the 500-coordinate code of Tandon and the 680-coordinate codes of Tang and Röhrig. Use `python3 -IB audit/tang.py .work/heterogeneous --roehrig --fetch`. The exact size comparison at length 680 favors Röhrig. These finite codes fall below the marked bounds.

The [input digests](sources.json) pin 38 public files. The [fetcher](fetch.py) needs Git and network access only to populate missing inputs. The replays read data without executing downloaded programs. Use the C scanner built above for the separate check of cycle 23.

```sh
python3 -B fetch.py .work/donors
python3 -B replay.py .work/donors .work/replayed
python3 -IB audit/successors.py .work/donors --trees .work/sparks.git --fetch
python3 -IB audit/cubes.py .work/allpairs .work/replayed/c23.json.gz
python3 -IB audit/du.py .work/donors
python3 -B audit/wright.py .work/donors .work/replayed
python3 -IB audit/liu.py .work/donors .work/replayed
for name in kawane wright liu; do
    python3 -IB audit/cubes.py .work/allpairs --witness .work/replayed/$name.json.gz .work/replayed/$name.report.json
done
c++ -O3 -std=c++20 audit/rectangles.cpp -o .work/rectangles
python3 -IB audit/truth.py .work/donors .work/rectangles
```

The [decoder](replay.py) rebuilds [13 certificates](data/replays.json) from LVfa, Sparks's first witness, LaVerdi, Feng, Sparks X002, Ahmed, and Casey-allard cycles 4, 5, 19, 20, 21, 22 and 23. The [December 7 original](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07) and [successor](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/708730d9ba17032513c8e515c315d2201c7fe967/updates/2026-12-07) have identical numerical SHA-256 `e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1`. The successor reports formal verification. The [snapshot of all seven branches](data/sparks-heads.json) on December 19 contains two distinct blobs named `certificate.json`. The [tree comparison](audit/successors.py) identifies both with the recovered files. The X002 file is present on main, the publication branch and [the kernel branch](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/739d52abb3652990ab9701a56162cefbadf2795d/updates/2026-12-07). All seven have the earlier root file. Append `--current` to the tree comparison command to detect a changed branch list. Omit `--fetch` once the trees are present.

A [separate numerical reconstruction](audit/du.py) reads nine files from [Du's formalization](https://github.com/math-optimization-problems/c9a-shannon-capacity-c7/tree/8c4eb007ceb146f6ef0273c01f67d755992d4402/lower-bound-lean/C9a). It checks the factors, all side books, 106 operations and the 49 terminal products.

A [Python and C++ reconstruction](audit/truth.py) checks [both Truth Mines assemblies](https://github.com/tomato414941/truth-mines/tree/007efca4cef7f9f63221d57ec476a74ef0558c2a/experiments/seven-cycle-rectangle-repacking) over Ahmed's physical grammar. The [scanner](audit/rectangles.cpp) checks 10,945,178 summand pairs across 34,065 states. The two [reports](data/truth.json) include the exact counts.

The [Kawane and Wright replays](audit/wright.py) use [Devin Wright’s archive](https://github.com/d3lefts/d3lefts/tree/00a9c84cf18ef599bb3a0d493d9351b95eff1e3d/research/shannon-capacity-c7/2026-12-15). It includes [Reid Ryo Kawane’s certificate](https://doi.org/10.5281/zenodo.25129482), matching the [earlier published digest and integer](data/reported-kawane.json). Wright adds two products at width seven, increasing the count at that width by 31,141,760 with the same outside count. Both [reconstructed rates](data/wright.json) fall between Sparks X002 and Ahmed. A [further replay](audit/liu.py) of [Devin Liu’s certificate](https://github.com/devin-liu/c7-700-certificate/tree/3a124da150dbbc3b75146fc3fab955d67573aaf1) checks 545 five-letter sets, 126,096,463 side-product pairs and 242,011,000 terminal pairs. The [result](data/liu.json) lies strictly between Casey-allard cycles 20 and 21. This brings the number of length-700 replays from external data to 19. The [Mira reconstruction](marks/#reconstruct-the-input-and-repeat-the-search) checks the additional asymptotic comparison. The external Lean builds are outside this count. The [Bounds Ledger](https://u00dxk2.github.io/bounds-ledger/c/9a.html) and [Left to Solve](https://lefttosolve.com/p/itp-shannon-capacity-c7) are additional leads for comparison.

## Build the papers

All thirteen manuscripts use `amsart` and self-contained bibliographies. The command below rebuilds each source archive, extracts it to a new directory and runs pdfLaTeX there three times. The lower-bound archive includes the mathematical data and the split-pool verifiers and the independent reconstruction under `anc/`. It stores the tables as plain JSON.

```sh
python3 -IB package.py matching pencils energy marks paper frames windows symmetry trace-bound inertia tensor rigidity autocorrelation
```
