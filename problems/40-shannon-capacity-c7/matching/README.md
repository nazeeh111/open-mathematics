# Matching first and second marks in codes for the seven-cycle

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive with inputs and checkers](arxiv.tar.gz) · [Credits](NOTICE.md)

**$\Theta(C_7)>3.258852129545237$**. In the [stationary construction](../marks/) a child writes parts of its codewords into reserved positions at its parent. The [first matching construction](https://github.com/nazeeh111/open-mathematics/tree/2dbc72fe72f431d347897fce7f77af1ce68d4137/problems/40-shannon-capacity-c7/matching) lets the children use first marks in one batch and second marks in the preceding batch. This delay ensures that the location of the second mark can be compared after the first words agree.

Here a block can offer places to its children while using places at its parent. An instruction at a mark either selects a pool for an offered place or requests a joint word. Parts of that word can occupy private intervals in the requesting copy. The [separation proof](construction.tex) explains why assignments with opposite roles must use a common code in common physical positions. The [counting proof](count.tex) includes the 300 letters of the two blocks and the 1,350 letters reserved for private entries. The [internal construction](reassign.tex) adds 450 more private letters inside two local codes. Every copy, including a root or an extra copy, then has 2,100 coordinates. Unused letters in the private intervals are free.

| Request rule | Pools per width | Types | Signatures | Strict lower bound |
|---|---:|---:|---:|---:|
| [Right, by rank](plan.json) | 1 | 18 | 139 | 3.258850315248 |
| [Right, by slot](slots-plan.json) | 1 | 18 | 139 | 3.258850409347 |
| [Right, by slot](labels-plan.json) | 2 | 36 | 295 | 3.258850451860 |
| [Both sides, with private entries](both-plan.json) | 2 | 36 | 333 | 3.258851288707 |
| [Revised probabilities and assignments](tuned-plan.json) | 2 | 36 | 299 | 3.258851323302 |
| [Choosing which marks to offer](select-plan.json) | 2 | 36 | 293 | 3.258851396575 |
| [Private partners at internal positions](inner-plan.json) | 2 | 36 | 297 | 3.258851873685 |
| [Two four-entry lists](quartets-plan.json) | 2 | 36 | 297 | 3.258851888019 |
| [New five-letter sets](ports-plan.json) | 2 | 36 | 297 | 3.258851982145 |
| [Reassigned policies and probabilities](prices-plan.json) | 2 | 36 | 297 | 3.258852000221 |
| [Changes at selected occurrences](branches-plan.json) | 2 | 36 | 297 | 3.258852007389 |
| [Trees chosen by width](shapes-plan.json) | 2 | 36 | 297 | 3.258852018161 |
| [New unions of products](products-plan.json) | 2 | 36 | 291 | 3.258852020451 |
| [33 groups with two distinguished entries](paired-plan.json) | 2 | 36 | 291 | 3.258852084906 |
| [46 groups and reassigned policies](rebalance-plan.json) | 2 | 36 | 291 | 3.258852122977 |
| [Five revised lists](revised-plan.json) | 2 | 36 | 291 | 3.258852123322 |
| [Twelve additional second positions](offers-plan.json) | 2 | 36 | 295 | 3.258852124626 |
| [Split pools](partition-plan.json) | 2–7 | 76 | 664 | 3.258852126518 |
| [Reassigned partners](consolidated-plan.json) | 2–7 | 70 | 636 | 3.258852127116 |
| [Refitted distributions](refit-plan.json) | 2–7 | 70 | 564 | 3.25885212785586 |
| [One new grouped list](reroute-plan.json) | 2–7 | 70 | 525 | 3.25885212789638 |
| [Pools by role frequency](refined-plan.json) | 2–7 | 88 | 659 | 3.25885212821363 |
| [Shared policy changes](shared-plan.json) | 2–7 | 88 | 725 | 3.25885212822841 |
| [One common bit per copy](phased-plan.json) | 2–7 | 88 | 701 | 3.258852128230299 |
| [Common bit with Pulikkoonattu’s products](augmented-plan.json) | 2–7 | 88 | 701 | 3.258852129259142 |
| [Recombined products](recombined-plan.json) | 2–7 | 88 | 701 | 3.258852129543642 |
| [Unequal phase probabilities](biased-plan.json) | 2–7 | 88 | 790 | 3.258852129544913 |
| [Four phases](mixture-plan.json) | 2–7 | 88 | 800 | **3.258852129545237** |

The [finite parameters](count.tex) determine a length $d$ and a code of size $M=\lfloor 3.258852129545237^d\rfloor+1$ in Theorem 15.1, using the [final totals](mixture-totals.json) in equations (7) and (13). The [integer comparisons](integer.tex) give $M^e>K^d$ against the preceding witnesses, the finite realization of Mira’s threshold in [the stationary paper](../marks/main.pdf), the [18 earlier counts](../marks/comparisons.json) and [Liu's count](../data/liu.json) at length 700. Section 12 also compares both [certificates of Pulikkoonattu](../audit/pulikkoonattu.md). Section 17 compares the [three December refinements](../README.md#december-comparisons) of Mira’s construction by the same integer test. The witness at length $d$ is implicit. These calculations prove a strict capacity lower bound. The all-powers upper bound remains Lovász’s.

## Verification

### A common phase in each copy

**Theorem 11.7.** Starting from the [preceding certificate](https://github.com/nazeeh111/open-mathematics/tree/e4ce60a774acbcf6fa2cc172728576c1d2b9c820/problems/40-shannon-capacity-c7/matching), the [phase plan](phased-plan.json) improves the previous threshold by $0.000000000001889$. It keeps the physical instructions, policies and grouped calls of [version 19](shared-plan.json). Each copy uses one independent fair bit. For each value of the bit, the list of vectors in `phases` gives the probabilities in the nonsingleton menus in order, with denominator $10^{42}$. Zero entries disable individual instructions. Conditional on this bit the schedule entries are independent, including at separate addresses using the same policy.

The integer calculation uses the two conditional tables separately. In each right table it replaces $L'$ by $\lfloor L'/2\rfloor$ before multiplying. The bit belongs to the alternative and is tested against the schedule exactly once. No left term from one phase is paired with a right term from the other. The [89 decreases](phased-cuts.json) apply to the sum of the two products. [Totals](phased-totals.json) give 701 positive signatures and 88 balanced types. The direct enumeration and independent polynomial calculation count 35,989,286 alternatives, including 2,423,234 with a repeated demand. The resulting tables match in all 701 masses and 61,688 demand entries. The smallest gain occurs at $((41,Q),(16,Q))$. Even the one-sided test gives at least 2,718,942,590 times the required mass for each reduction.

From the parent problem directory, run the following commands.

```sh
python3 -IB matching/partition.py --phased --derive
python3 -IB audit/multiplicity.py --phased
python3 -IB audit/partition.py --phased
```

Run `python3 -IB audit/phase_examples.py` from the parent problem directory for the two additional [examples](../audit/phase_examples.py) contributed by the independent review. The first sums the probabilities over 165,888 successful two-step paths with the two conditional menus of policies 35 and 87. The second encodes and decodes 361 continuations at length 180, using four actual partial words, and checks all 64,980 pairs. The examples test the rules used in the proof. The size of the full witness is determined by the theorem.

### Revised product codes

**[Theorem 12.1](recombined.tex)** starts with the [common-bit plan](phased-plan.json). The [augmented plan](augmented-plan.json) uses [Pulikkoonattu’s product graph](../audit/pulikkoonattu.md) with our 44 pools. Refitting the probabilities and prices gives $3.258852129259142$. The [recombined plan](recombined-plan.json) then changes the unions at nodes 171 and 191, appends 21 nodes and redirects 20 outputs. A second fit gives $3.258852129543642$. Both certificates use the original choice for group 35 and the choice of Theorem 11.4 for group 43.

For each plan the proof checks all 207 pairs of outputs required by the construction and all 12,875,466 comparisons per side. The [first](augmented-cuts.json) and [second](recombined-cuts.json) sets of 92 decreases leave every retained mass positive. In the second plan the minimum gain occurs at $((36,Q),(15,P))$. Counting a repeated demand only once breaks 26 balances. The [proof of separation](recombined.tex) follows the first differing partial choice through the continuation and covers every implicit word.

From the problem directory or the extracted `anc` directory run

```sh
python3 -IB matching/partition.py --recombined --derive
python3 -IB audit/multiplicity.py --recombined
python3 -IB audit/partition.py --recombined
```

Use `--augmented` in all three commands for the first plan of the theorem. To reproduce the table digest for either plan, add `--rows TABLE.json` to the direct enumeration in the third command, using a new file.

The [additional product checks](../audit/product_examples.py) expand all 12,236 words at node 171. The program checks its 74,853,730 internal pairs and the 1,293,455,324 pairs with node 85 using one bit per word. Changing the second factor of one product from node 7 to node 3 would allow a collision. The same program uses four actual partial words at node 202 to reconstruct 217 continuations at length 37. It checks their 23,436 pairs, including six that first differ after five common choices. Run `python3 -IB audit/product_examples.py` from the parent problem directory.

### Unequal probabilities

**[Theorem 13.1](biased.tex)** gives $3.258852129544913$, an increase of $0.000000000001271$ over Theorem 12.1. In the [plan](biased-plan.json) the two phase probabilities are $0.510355184922410$ and $0.489644815077590$. The common phase is tested once per copy, even with no instruction to test. Left and right choices are multiplied only within a phase. The [example of rows 324 and 236](../audit/table_examples.py) shows how a product of the marginals could count a pair that never occurs.

The plan adds 23 instructions at eleven policies. All offers are still on the left. The 103 physical lists have 429 nonempty role vectors. Of the 790 signatures, 524 occur in the first phase and 672 in the second. The [90 decreases](biased-cuts.json) balance every type. The smallest floor of available mass divided by required mass is $794615379985$, for supply $[29]$ and demand $[6,29]$. The minimizing signature in (19) is $((2,Q),(4,P))$. Omitting a repeated type breaks 22 balances. Grouping role frequencies by width causes 488 gain tests to fail. A replay resumed after the first 3,147,060 choices, and produced the same 15,993,570 bytes as the separate reconstruction.

[Theorem 14.1 and Proposition 14.2](profiles.tex) give an entropy test for complete instruction tables, a bound on the number of active tables and a price formula. At fixed conditional laws the role term is convex in the table probabilities. One may therefore move to an endpoint of a balance-preserving segment until at most 89 tables remain. This does not prescribe the length used in Theorem 13.1. The [supplementary tests](../audit/table_examples.py) include an abstract reduction from 90 tables to 89, a calculation of the contribution from unused addresses and a price optimum approached only at a boundary.

From the problem directory use the following commands. The optional checkpoint in the last command binds a partial traversal to its inputs, expansion and program. Omit that option for a fresh replay.

```sh
python3 -IB matching/partition.py --biased --derive
python3 -IB audit/multiplicity.py --biased
python3 -IB audit/table_examples.py
python3 -IB audit/partition.py --biased --checkpoint biased.state
```

### Four phases

**[Theorem 15.1](mixture.tex)** proves $\Theta(C_7)>3.258852129545237$. The increase over Theorem 13.1 is $0.000000000000324$. The [four-phase plan](mixture-plan.json) keeps all its physical codes, addresses and menus. A single phase is chosen per main copy. Conditional on that phase, each address draws an independent instruction. The four phase weights have numerators $331730466397045,178625356372334,200669880905659,288974296324962$ over $10^{15}$. Unused addresses sum out. Even for no tests, the phase probability enters once. At a fixed schedule two accepted proposals cannot disagree about the phase.

There are 526, 527, 634 and 567 positive supply signatures by phase, with 800 in their union. Before the [90 reductions](mixture-cuts.json), demand exceeds supply at types 27, 29, 35 and 85 only. The smallest integer part of the available mass divided by the required reduction is $1832612318748$. The class has supply $[29]$ and demand $[6,29]$. After reduction all 88 types balance. The least floor in (19) is $116749991390117148889256$ at $((2,Q),(4,P))$. Counting each repeated request once breaks 24 balances and replacing pool frequencies by width frequencies fails 493 gain tests.

Use Python 3.11 or later in the problem directory or the extracted `anc` directory. All inputs for the lower bound are included. The literal traversal saves a checkpoint after each product. Use fresh output names, and reuse the traversal command after an interruption.

```sh
mkdir -p .work
python3 -IB matching/partition.py --mixture --derive
python3 -IB audit/multiplicity.py --mixture --rows .work/polynomial.json
python3 -IB audit/partition.py --mixture --checkpoint .work/mixture.state --rows .work/literal.json
cmp .work/polynomial.json .work/literal.json
python3 -IB audit/four_phases.py --rows .work/literal.json
python3 -IB audit/phase_cost.py
```

The [reviewer's reconstruction](../audit/four_phases.py) also runs without `--rows`. It imports no project modules. It checks the 223-node graph and 103 physical lists, verifies all 12,875,466 required comparisons per side, and rebuilds the table of 800 retained masses and 70,400 demands. The full table occupies 16,326,944 bytes. Solving (7) by a geometric sum gives the length $d_{24}$ modulo $1000000007$ and $1000000009$ as $350343799$ and $741739541$. These residues check the length calculation. The proof uses the integer recurrence itself.

**[Proposition 16.1 and Theorem 16.2](phasecost.tex)** concern the law $P$ of all instructions on the two sides before agreement tests, with the phase omitted. Matching the support of $m$ independent copies requires exactly $4^m$ product components. For one copy a mixture of three is at total variation distance greater than $1/24$. With error tending to zero the asymptotic rate lies strictly between $1.954491835$ and $1.954491838$ bits per copy. The [probability checks](../audit/phase_cost.py) and the independent reconstruction certify the event matrix, erasure probabilities and entropy bounds. A different instruction law may still give as high a capacity bound with fewer choices.

The [Lean 4 replay](../lean/Matching.md#four-phases) starts from the retained entries. The written proof supplies their physical meaning and the counting and routing hypotheses.

### Comparing all eleven split-pool plans

Use Python 3.11 or later from the parent problem directory or the extracted `anc` directory. These commands require no network or numerical optimizer.

```sh
python3 -IB matching/partition.py --shared --derive
python3 -IB audit/partition.py --shared
python3 -IB audit/multiplicity.py --shared
```

Use `--mixture` for the four-phase plan. Use `--phased`, `--augmented`, `--recombined` and `--biased` for the four plans with a common bit. Replace `--shared` by `--refined` to check the preceding 44-pool plan. Use `--reroute`, `--refit` or `--consolidated` for the three 35-pool plans. Omit the flag to reproduce the 38-pool plan. The [first program](partition.py) checks the input arrays and all row witnesses. It recomputes the reductions in integer mass. The [second program](../audit/partition.py) reconstructs the local words and visits each alternative individually. The [third](../audit/multiplicity.py) imports no project code. It checks physical separation by intersections of binary cubes, evaluates polynomials for the multiplicities of parent types and checks the length by two recurrences. It includes tests of incorrect pool indices, role frequencies and multiplicities.

| Plan | Types | Signatures | Alternatives | With repeated parent types | Minimum floor of $10^{35}$ times the excess in (19) |
|---|---:|---:|---:|---:|---:|
| [38 pools](partition-totals.json) | 76 | 664 | 17,380,225 | 812,938 | 2228117976496129617029536 |
| [35 pools](consolidated-totals.json) | 70 | 636 | 20,420,324 | 1,457,480 | 9567907724875777810848747 |
| [Refit](refit-totals.json) | 70 | 564 | 28,731,780 | 3,205,908 | 126476269907607877197446 |
| [Reroute](reroute-totals.json) | 70 | 525 | 25,749,614 | 2,980,786 | 117905883135000642461931 |
| [First 44 pools](refined-totals.json) | 88 | 659 | 34,767,742 | 2,874,818 | 174756985246919078340683 |
| [Common changes](shared-totals.json) | 88 | 725 | 49,466,966 | 3,866,196 | 151629984638918244268598 |
| [Common bit](phased-totals.json) | 88 | 701 | 35,989,286 | 2,423,234 | 127516139489679794430976 |
| [Augmented](augmented-totals.json) | 88 | 701 | 35,989,286 | 2,423,234 | 138276285823339219984317 |
| [Recombined](recombined-totals.json) | 88 | 701 | 35,989,286 | 2,423,234 | 144857569520821728459162 |
| [Unequal probabilities](biased-totals.json) | 88 | 790 | 32,098,880 | 1,769,912 | 104386731676754496824231 |
| [Four phases](mixture-totals.json) | 88 | 800 | 39,837,111 | 1,918,092 | 116749991390117148889256 |

The [78 decreases](partition-cuts.json) and [70 decreases](consolidated-cuts.json) are taken from classes of alternatives with a fixed ordered supply and a fixed multiset of requests. They lower the estimated weights while leaving all words in each chosen class available. In the second plan each correction acts on a single balance. The [proof](partition.tex) shows why the corrections are feasible and how the integer frequencies determine the tree. With $Z=Y Z_0$ the final normalizers have 4,556 and 4,373 bits. The retained tables have SHA-256 digests `f8f734217dfd831a7fb29626916ca9b69b17a28bdd9d51581726cf5bc95c2ffe` and `8141ac95bd34f2cebe558b0dd4992a9197ecc2836b3477b1c94f23d4121b562f` in the `--rows` output of the direct enumeration.

**Theorems 11.4 and 11.5.** The refit changes the probabilities and partner choices. The next step changes group 43 on right rows 522, 523, 1682 and 4290. Instead of one private partner of width 14 it uses a parent position of width one in pool 1 and a private entry of width 13. The first distinguished entry is second in the list. Its location in the word stays fixed. Only the parent partner incurs a demand. All four entries contribute to the word weight.

Theorem 11.5 partitions requests of the same width by the fraction of their weight in each role, splits supply instructions and balances the roles again. This gives 51 supply policies, 65 ordinary request policies and 46 groups. Of 88 initial imbalances, 21 are positive and 67 negative. Two of the [88 decreases](refined-cuts.json) act jointly on types 3 and 6. The decreases for $([3,6],\varnothing)$ and $([29],[6,29])$ have sizes $v$ and $w$ with $w>v$. They remove $v e_3+(v-w)e_6$ from the imbalance. Treating each record as a separate correction to one type would fail here. Counting a repeated request only once would break 26 balances. The minimizing signature is $((11,Q),(15,Q))$.

**Theorem 11.6.** The new [plan](shared-plan.json) keeps the assignments of the 44 pools and all local codes. The distribution of instructions at a policy changes together at every occurrence. Right policies 85, 86 and 87 merge. Policy 3, for example, now assigns pool 22 with probability $0.357577167658018$ in both rows 5 and 963. The calculation uses 51 supply policies, 63 ordinary request policies and 46 groups. Each of the [88 decreases](shared-cuts.json) corrects one type.

To see why the correction check uses more than the totals, take the class with supply $[84]$ and demand $[32,84]$. The two individual demand totals do not tell us how often these types occur together. The one-sided availability test in the [proof](partition.tex) and the [multiplicity check](../audit/multiplicity.py) gives a ratio of at least $204877621438$ to the proposed decrease for this class. This is the smallest integer floor for all 88 decreases. The direct expansion exhausts no class. Counting a repeated demand only once would break 30 balances. The minimizing signature for the gain test is $((17,Q))$.

The following are SHA-256 digests of the retained tables from `--rows`. Each table was independently regenerated from the physical data. The length $d_{23}$ has residues $73617172$ and $832421477$ modulo $1000000007$ and $1000000009$, respectively.

| Option | Bits of $Z$ | SHA-256 |
|---|---:|---|
| `--refit` | 4,294 | `96af52a72c5ae37d6ae760910e292c329669941a834d0a7c896efc39a0459f2c` |
| `--reroute` | 4,276 | `6b7a4b49e8d8a200ac88721fd094f3e942cac624bee29713584fb8c3386d41f9` |
| `--refined` | 4,938 | `9f634537cd7de857e61cc1c9bcdee86074af70ce8ef15ab24692965908557247` |
| `--shared` | 5,006 | `a4898a7ce679216818660e57656db6135df2f6261845bd7e083f884e845bd1c8` |
| `--phased` | 5,406 | `b2d3a9849038495fdf303302a4c0d2b1c16354f0287ae5aa647b4cf3c6dc834d` |
| `--augmented` | 5,308 | `ddbcc7e82a812d7a7f69e172c0182a6a98968b3edad434c0e849c4c29706d810` |
| `--recombined` | 5,432 | `74c016b62b7aafe606be97254113fce8349c8d91900eb0897e5005c02c908180` |
| `--biased` | 5,563 | `6c7b24ce286f91eb6f8800d06e6d7db767266c3ee58d57725802ca16988642df` |
| `--mixture` | 5,438 | `215bdb2802822f27422eeed4b717ba7a159d56d3f641ba763b5be1c52cca7548` |

A check suggested by the second independent Codex review uses left rows 799 and 1036, numbered from zero. Both rows have first tag $(0,0,Q)$ and opposite second roles at slot 1. In the first plan both supplies use policy 0 in pool 27. In the second, policy 0 gives pool 25 or 10 and policy 42 gives pool 10. Thus row 1036 realizes the minimizing signature $((27,Q),(27,Q))$ in the first plan and can realize $((10,Q),(10,Q))$ in the second. The first instruction must be shared when comparing the two rows.

The [group 43 test](../audit/partner.py) comes from the independent review. Run `python3 -IB audit/partner.py` from the repository's problem directory. In the 44-pool plan pair left row 19 with right row 523. The supplies have type indices $(83,0)$, numbered from zero. Neither $[0]$ nor $[1]$ is cut at this signature. The four entries of widths $(7,9,1,13)$ permit the all-$B$ product. Use the mapped atom 6877 throughout. Replacing just the last five-letter unit in the width-seven entry by 24 changes the second local role to $Q$, still in row 523. Omitting the free prefix would identify these words. Replacing just the parent unit or the last private unit by 5152 instead keeps every role. Each change gives a pair that separates only at the altered entry.

### Earlier plans

From the parent problem directory or the archived `anc` directory use Python 3.11 or later and a C11 compiler.

```sh
python3 -B matching/bilateral.py
cc -O3 -std=c11 audit/allpairs.c -o allpairs
cc -O3 -std=c11 audit/bilateral.c -o bilateral
python3 -IB audit/bilateral.py ./allpairs ./bilateral
python3 -IB audit/spread.py
python3 -B matching/bilateral.py --tuned
python3 -IB audit/bilateral.py ./allpairs ./bilateral matching/tuned-plan.json matching/tuned-totals.json
python3 -IB audit/spread.py --plan matching/tuned-plan.json --claim matching/tuned-totals.json
for version in select inner quartets ports prices branches shapes products paired rebalance revised offers
do
  python3 -B matching/bilateral.py "--$version"
  python3 -IB audit/bilateral.py ./allpairs ./bilateral "matching/$version-plan.json" "matching/$version-totals.json"
  python3 -IB audit/spread.py --plan "matching/$version-plan.json" --claim "matching/$version-totals.json"
done
python3 -IB audit/examples.py
python3 -IB audit/tree_test.py
python3 -IB audit/quartets.py
python3 -IB audit/reconstruct.py
python3 -IB audit/branches.py
python3 -IB audit/couplings.py
python3 -IB audit/paired_examples.py
python3 -IB audit/reassignments.py
python3 -IB audit/group_order.py
```

The [first computation](bilateral.py) checks the required pairs and solves 36 linear equations by integer elimination. It recovers the [counts](both-totals.json). The [second computation](../audit/bilateral.py) rebuilds the input using translates of binary cubes, tests the comparisons directly in C and checks every balance by substitution. The checks cover 63,369,790 side-product pairs, 695 comparisons at unions and 12,875,466 required pairs on each side, as well as the products within the joint codes.

The [third computation](../audit/spread.py) expands each block before multiplying. For the first two-sided certificate it counts 9,858,440 positive alternatives, with repeated parent types in at least one block in 4,189,168 of them. It also checks the finite estimates by rational arithmetic. All three give the same minimum over 333 gain floors, $33551350466739013097355521$ in units of $10^{-35}$. The SHA-256 digest of the 29,210-bit total $Z$, serialized by `hex(Z)` in ASCII without a newline, is `b02c32a0d5429926e13af5e002bd2ce2997e8bbcd908b2f071641dbf52d25ba2`.

The [revised counts](tuned-totals.json) give 299 positive signatures and 9,923,726 positive alternatives. There are 1,354,688 with a repeated parent type in at least one block. The least of the 299 gain floors is $34145986978478214110012666$, attained at the empty signature. The total has 27,888 bits, with SHA-256 `efa6ad36cf6bc828b51026a4198fe1ac093f72b69a90d10ce16e6cec04407a89` in the same format.

For the [selected offers](select-totals.json) and [internal codes](inner-totals.json) the corresponding results are as follows. Both minimum gains occur at the empty signature.

| Plan | Alternatives | With repetition | Minimum gain floor | Bits of $Z$ |
|---|---:|---:|---:|---:|
| `select` | 7,756,356 | 627,610 | 33137357982120411664157174 | 26,945 |
| `inner` | 8,041,846 | 263,778 | 54276837551772101881519050 | 27,779 |
| `quartets` | 8,041,846 | 263,778 | 33341934148319063238898863 | 27,725 |
| `ports` | 8,041,846 | 263,778 | 32180764763535798625686004 | 27,763 |
| `prices` | 8,240,096 | 421,286 | 32725231245803546795916874 | 27,724 |
| `branches` | 8,240,096 | 421,286 | 33666071857771565968027038 | 27,706 |
| `shapes` | 8,240,096 | 421,286 | 35623791186237868057847587 | 27,754 |
| `products` | 5,912,756 | 524,688 | 36628286317945972464612506 | 27,168 |
| `paired` | 5,986,979 | 524,688 | 41676050880016443079331042 | 27,096 |
| `rebalance` | 6,250,188 | 532,998 | 36567229503166356642077843 | 26,833 |
| `revised` | 5,879,567 | 498,314 | 38823629921602063236351573 | 26,853 |
| `offers` | 5,851,822 | 495,220 | 35827536329619829948906773 | 26,614 |

- `select` gives `ae080413c67cdee776bc752138575b6064e122fee36b3d65712c8f117e4ee4bc`.
- `inner` gives `8444534bc7c3a2b9824fce28109179fb591463c7b39b211786b77b07e9af09cc`.

The digests for `quartets` through `prices` are in [Section 8](quartets.tex). The [four-entry test](../audit/quartets.py) checks the two input tables and verifies all nine transitions, all 784 product pairs and the extra separation of labels F and H at the third entry. A [separate reconstruction](../audit/reconstruct.py) verifies the calculation starting with the earlier side-book separation. It tests failure under changes to the supply order, a tree, the five-letter inputs and the threshold.

The digests for `branches` through `products` are in [Section 9](refinement.tex). The [product test](leafdag.py) checks five-letter neighborhoods and recursively tests unions at common splits. The [second test](../audit/signed.py) uses binary cubes and signed counts. There are 207 required comparisons at the outputs of each table. The [example calculation](../audit/branches.py) checks the change from 824 to 860 words of role Q at one entry, the loss of two separations and an actual collision under global replacement.

[Section 10](coupled.tex) gives the last four digests and the new placement rule. The [row-group check](../audit/couplings.py) verifies the prefixes, role partition and five required comparisons inside each group, including 230 comparisons in the last plan. It rejects a reversal of the slots and a change of width in the example. Both geometry checkers also scan every required comparison with the other rows. A [further reconstruction](../audit/paired.py) verifies the row pairs and the exact thresholds directly from the underlying data. The [example program](../audit/paired_examples.py) runs this reconstruction first, then tests words differing only in the filled prefix of row 495 and pairs that separate only in the parent or private entry. These tests came from the independent review of Theorem 10.1.

The [new tests](../audit/reassignments.py) check all five changes to the grouped lists and the twelve changes to the left supply order. They rebuild both plans of Theorem 10.3 and check the exact comparison at exponent 100. Changing the supply order to increasing physical slot order at these twelve rows loses six required witnesses. Dropping the parent entries in the grouped requests upsets the four type balances in pools 2 and 13. Adding false demands for all secondary local entries upsets 14 balances.

The [terminal test](../audit/group_order.py) explains a limitation of the totals. In 28 groups, including the group starting at 522, kind one precedes kind zero. Assuming kind zero always comes first would give 56 incorrect roles while leaving all the remaining-factor tables unchanged. Both geometric checks determine the roles directly from the physical prefixes.

The [example tests](../audit/examples.py) distinguish the prescribed supply order from physical slot order. Sorting the offers loses 63 required comparisons for `inner`. They also check an example where the projections are confusable and a common private interval supplies the witness. The [private tree search](trees.py) uses the 21 label comparisons verified by these tests. The [recurrence test](../audit/tree_test.py) compares its exact answers against all 550 trees through width five for 19 objectives and two rates. It also tests width 15 at the stated rational lower bound.

The repository also supplies a [table-only replay](../audit/two_sides.py) and [small matching tests](../audit/schedule.py) written during a separate Codex review. Run `python3 -IB audit/two_sides.py`, `python3 -IB audit/two_sides.py --tuned` and `python3 -IB audit/schedule.py` from the parent problem directory. The latter tests cover 69,120 permutations, 12,607 signature profiles and all 102,080 pairs in two small schedules. They supplement the proof for arbitrary heights and batch sizes.

The [Lean 4 replay](../lean/Matching.md) starts from the expanded sums. It covers [354 arithmetic statements](../lean/offers-audit.json) for the second certificate of Theorem 10.3, [358](../lean/tuned-audit.json) for Corollary 6.2 and [392](../lean/both-audit.json) for the first two-sided schedule, all without axiom dependencies. [Local proofs](../lean/products-contacts.json) cover the new product trees and role counts. [Coupled.lean](../lean/Coupled.lean) proves separation in the two slots under a common placement. [Alignment.lean](../lean/Alignment.lean) proves the delayed comparison argument under local hypotheses. [Pool.lean](../lean/Pool.lean) and [Multinomial.lean](../lean/Multinomial.lean) verify the matching probability, cancellation and type bounds. [BatchTable.lean](../lean/BatchTable.lean) gives the interior batch estimate for all refinements of the checked sums. The [concrete replays](../lean/Matching.md#an-interior-batch-at-the-certified-prices) include both plans of Theorem 10.1 and both of Theorem 10.3. The [endpoint bounds and weighted average](../lean/Matching.md#leaves-spare-places-and-the-average-over-schedules) give the code at the stated length from the aggregate count. [ExactLength.lean](../lean/ExactLength.lean) now derives the tree size and number of batches from the table and height. [Phases.lean](../lean/Phases.lean) checks the probability and uniqueness of a proposed phase for one copy, including copies with no instruction tests. The paper proves the local hypotheses and the count for the concrete schedules.

## Search

The [four-phase search](mixture_search.py) starts with the [unequal two-phase plan](biased-plan.json), splits each phase and fits the resulting conditional probabilities. For reproducibility, the saved search used NumPy and SciPy, with one numerical thread. Running the two commands in sequence reproduced the certified plan byte for byte. A repeated invocation verifies the receipt against the saved file. Verification above uses no optimizer.

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B matching/mixture_search.py .work/four --steps 4
python3 -B matching/mixture_search.py .work/four --steps 18 --emit
cmp .work/four/phase4-18.json matching/mixture-plan.json
```

The [search for unequal phase probabilities](lottery_search.py) starts with [the recombined products](recombined-plan.json). The first fit moves the probability of a phase together with the probabilities of its instructions. The second fits an enlarged set of menus. It keeps 23 of the 28 additional instructions on the short list. The list is a search input. Neither optimality nor an exhaustive search is needed for the integer proof.

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B matching/lottery_search.py .work/probabilities --through phase
python3 -B matching/lottery_search.py .work/probabilities
cmp .work/probabilities/expanded.json matching/biased-plan.json
```

The run used NumPy and SciPy. It reproduced the plan byte for byte and verified and reused both saved stages on repetition. Changes in floating-point rounding can change a search result. All three verification commands above are independent of the fit.

The [product search](product_search.py) refits the probabilities and prices of Theorem 12.1, starting from [version 20](phased-plan.json). It reads the two proposed graphs and constructs the intermediate change of two products. The choices of products are described in [Section 12](recombined.tex). The script recomputes the prices from the rounded probabilities at the last step. With NumPy and SciPy in the repository environment, the following run reproduced both certified plans byte for byte. Rounding can differ between installations.

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B matching/product_search.py .work/product-refit --through augmented
python3 -B matching/product_search.py .work/product-refit
cmp .work/product-refit/augmented.json matching/augmented-plan.json
cmp .work/product-refit/recombined.json matching/recombined-plan.json
```

Repeat the second search command to verify and reuse all four saved stages. The proof checks above take only integer inputs and need no optimizer.

The [common phase search](phase_search.py) for Theorem 11.7 starts from the [plan of Theorem 11.6](shared-plan.json). At each ordinary policy it moves the two probability vectors equally in opposite directions, first screening directions by the quadratic term of the objective. It ranks the surviving proposals by the full product. It then allows both distributions to move independently, solves the balances again, and finally adjusts the threshold and rounds the result.

Run in an environment with NumPy and SciPy. The second command resumes from the saved state, including both distributions and the prices. The inputs, source versions and checkpoint values are checked by digest. The last command tests the proposed integers without changing the published data.

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B matching/phase_search.py .work/phases --steps 7 --verify-derivatives
python3 -B matching/phase_search.py .work/phases --steps 19 --emit
python3 -IB matching/partition.py --trial .work/phases/trial19.json
```

Solver rounding can change the last digits or stop a search earlier. The two independent verification programs use the recorded integers. The run resumed after seven steps and produced the published plan byte for byte after step 19.

The [common update](share_search.py) for Theorem 11.6 first pools all occurrences using a given distribution. The linear program optimizes one update per policy, so an interpolation between the old and proposed probabilities does not require new labels. We accept a change only after solving again for the prices. The program next adjusts the active probabilities by the [analytic derivatives](role_prices.py). When the common update gives no improvement it also checks separate changes on the underlying comparison components. The run that found the certificate used half the proposed step and then three changes of the probabilities.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B matching/share_search.py .work/shared --rounds 1
python3 -B matching/share_search.py .work/shared --rounds 5 --emit
```

The second command checks the saved input hashes and continues the same run. With the solver path above, compare `.work/shared/trial5.json` with `matching/shared-plan.json`. A different platform can produce a different result. The three exact checks in the verification section are independent of this search. To continue from the new plan in a fresh directory, add `--seed matching/shared-plan.json --keep 40 --fallback 38`. Use `python3 -IB matching/partition.py --trial PATH` for candidates strictly above the current threshold.

The [pool refinement program](refine_pools.py) uses NumPy and SciPy. Its [partition search](split_pools.py) sorts uses of a pool by the share of role $Q$ at the current prices. Each request stays whole. It optimizes cuts between successive requests and allocates extra pools across widths by two dynamic programs. The [price calculation](role_prices.py) differentiates the logarithm of the score, solves for price changes, then applies the resulting quadratic approximation on the probability simplices. Each accepted change is balanced again. Neither a numerical optimum nor the prediction of a gain proves the bound.

The following run starts at the second plan of Theorem 11.4. The search which produced Theorem 11.5 split 35 pools into 45, ran five linear updates, took six steps with the analytic derivatives, then alternated probability changes, deleting a sparsely used pool and changing partner lists. The mixed phase stopped after 15 steps. The final rounding changes the threshold and recomputes the physical weights there. Solver versions and floating-point arithmetic can affect the path.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B matching/refine_pools.py split matching/reroute-plan.json .work/p45 --extra 10
python3 -B matching/refine_pools.py linear .work/p45/step-000.json .work/lin45 --rounds 5
python3 -B matching/refine_pools.py newton .work/lin45/step-004.json .work/new45 --rounds 6 --check
python3 -B matching/refine_pools.py mixed .work/new45/step-005.json .work/mix44 --rounds 15 --emit
```

Use the same command to resume an interrupted phase. Increasing `--rounds` extends a run. Inputs and the preceding plan are checked before each restart. The `--check` option tests directional derivatives by symmetric finite differences. Use `--emit` to request a candidate. If the program produces `.work/mix44/trial-015.json`, compare it with `matching/refined-plan.json` and use the `--refined` checks. To continue from the first 44-pool plan, use the split phase with `matching/refined-plan.json`, a fresh directory and `--mass 0.000001`. Omitting `--extra` selects an available split by estimated gain.

For the [35-pool search](pool_search.py) use the same directory for successive runs. This varies the distributions on the ordinary instructions and the partner lists. Offers and requests retain their kinds. At each step a linear program accounts for the parent demand of the grouped requests and proposes new policies. The solver then balances both roles of each pool. With `--refine` it also solves for active probabilities. A higher score at the seed threshold is a search signal only. The `--emit` option recomputes the lists at a proposed new threshold.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B matching/pool_search.py .work/from35 --rounds 1 --keep 14 --refine
python3 -B matching/pool_search.py .work/from35 --rounds 2 --keep 14 --refine --emit
```

The saved inputs bind the seed, the programs, the integer data, solver versions and settings. Each round checks the hash of the preceding plan. Check a printed candidate with `python3 -IB matching/partition.py --trial PATH`. A new certificate needs the independent replay as well.

The [earlier numerical search](optimize.py) uses NumPy and SciPy. It starts from the certified policies, groups physical marks by the comparisons requiring equal instructions and evaluates lists with up to three partner entries. A linear program estimates the best instructions and their proportions. A nonlinear solve then balances the types and updates the prices. Run from the parent problem directory.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B matching/optimize.py .work/tune --keep 20 --rounds 6 --emit
python3 -B matching/optimize.py .work/tune --keep 20 --rounds 25 --emit
```

The second run loads completed rounds and extends the same search. In the [original search](https://github.com/nazeeh111/open-mathematics/blob/00c1ac24c2a432d9113b7d426fb11d841f25c6e2/problems/40-shannon-capacity-c7/matching/optimize.py), round 23 with numbering from zero gave `tuned-plan.json`. To search from that point in a new directory, add `--seed matching/tuned-plan.json`. The input stamps protect earlier work if the seed, table, search code or shortlist size changes. The final line identifies the proposed plan. Floating-point results can vary across platforms. Only exact checks certify a proposal. For example, for a trial file named `trial-0005.json`, use a fresh totals path.

```sh
trial=.work/tune/trial-0005.json
totals=.work/tune/check-0005.json
python3 -B matching/bilateral.py --plan "$trial" --save "$totals"
python3 -IB audit/bilateral.py ./allpairs ./bilateral "$trial" "$totals"
python3 -IB audit/spread.py --plan "$trial" --claim "$totals"
```

To vary the order and offers from the internal codes, use the commands below. A seed with `order` enables changes to the offer lists. The option `--reorder` enables this search on an earlier seed as well. A policy mixing offers and requests is skipped when emitting a plan. The options `--library` and `--closed` take plan filenames, the first to extend the private trees, the second to use the listed internal codes together with those trees. The numerical search uses a reference rate and its scores are only estimates.

```sh
python3 -B matching/optimize.py .work/extend --seed matching/inner-plan.json --keep 18 --relax 0.42 --rounds 2 --emit
python3 -B matching/optimize.py .work/extend --seed matching/inner-plan.json --keep 18 --relax 0.42 --rounds 4 --emit
```

For the two-pool plans, keep the choice of which slots make offers fixed while varying their policies and those of the requests. The first three saved rounds are read back by the second command. The example is a search test. Any improvement must pass the three exact computations above.

```sh
python3 -B matching/optimize.py .work/held --seed matching/prices-plan.json --keep 22 --relax .56 --fixed-offers --rounds 3 --emit
python3 -B matching/optimize.py .work/held --seed matching/prices-plan.json --keep 22 --relax .56 --fixed-offers --rounds 5 --emit
```

To extend the product plan while preserving its tables, use a fresh directory for this seed. The saved rounds include hashes of the starting data. A numerical proposal becomes a certificate only after exact replay.

```sh
python3 -B matching/optimize.py .work/products --seed matching/products-plan.json --keep 24 --relax .52 --fixed-offers --rounds 2 --emit
```

For a plan with two distinguished entries, `--fixed-offers` keeps the groups and their instructions. The program differentiates the sum with these groups present and reserves their demands when it solves the linear program for the other policies. To resume from the second plan of Theorem 10.3, use the same directory twice.

```sh
python3 -B matching/optimize.py .work/offers --seed matching/offers-plan.json --keep 32 --relax .55 --fixed-offers --rounds 1 --emit
python3 -B matching/optimize.py .work/offers --seed matching/offers-plan.json --keep 32 --relax .55 --fixed-offers --rounds 4 --emit
```

The [earlier numerical search](search.py) and the programs `labels.py`, `slots.py` and `check.py` remain available for the first three rows of the table. The separate [permutation tests](../audit/place.py) check the probability and multinomial formulas on small instances. See [Lean coverage](../lean/Matching.md) for the formal arithmetic and the parts of the argument that remain outside Lean.
