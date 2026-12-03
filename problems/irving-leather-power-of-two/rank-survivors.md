# Exact surviving-cut filters

This bounded implementation refines the directional middle-cut calculation for normalized full-cut lattice ranks exactly5,6,7,8. It owns only `rank-survivors*` files. The imported helper driver is frozen in `rank-survivors-base.py`; other research sources are not edited.

## Exact residual class

For a directional lattice J of rank q, each original unit u has a threshold j(u), or infinity. For nonempty forced S, let A be the union of the thresholds' principal ideals. If any threshold is infinite there are no surviving full cuts. Otherwise surviving cuts are exactly the filter of ideals I containing A, with actual rank t=q−|A|. Let K0=K(A) and K1=K(J). The earliest surviving cut has at least hmin=2(|K0|−|S|) cost before it: those unforced original marks must have been eliminated.

The residual market costs at most c=d+2(4−|S|). Its upper bound is:

* no surviving cuts: the width-three cost cap;
* actual rank0: `exact_one[hmin][c]`;
* actual rank1: the maximum `exact_two[r][hmin][c]` for max(2,|K1|−|K0|)≤r≤|K1|;
* actual rank2: the exported exact rank-two cost row;
* actual rank3: the exact rank-three cost row in `rank-three-exact.txt`, with no lower-rank maximum added.

A changed swap between the two residual cuts must involve only original units in K1, while every original mark in K1 minus K0 must change. This proves the rank-one r range. The generic at-most caps and unconditional cost bound may further intersect these exact caps. A domain with c<hmin+4t+8 is impossible: its earliest head, t lattice advances and final cut require those participations.

This exactness applies only to the forced-subset inequalities, including the full forced set. Arbitrary live-prefix continuation calls retain the reviewed at-most caps. Proper triple width-two restrictions, pair-multiplicity coefficients, Cauchy-style aggregation and per-key `refined-four.condition` remain as in the earlier tier.

## Inputs and checks

`survivor-caps.json` was exported by the independent upper task. The accepted digest is a15353d9888c74f660e419b4dacdeaab29f8628485f6785b91966dc95aa4b08d. It contains exact-one/two arrays indexed by guaranteed head minimum0..8 and total rotation-cost budget0..56, and an exact-rank-two budget row. Zero denotes an impossible relaxed domain. Its numerical proofs are inherited inputs, not independently rederived in this implementation.

The enriched signatures retain actual rank, bottom K0 and top K1 for every nonempty forced subset. Their compressed counts remain36,94,167 at q2,3,4. An independent ideal-set oracle checked14,655 forced subsets, verifying the exact filter, its rank, and both endpoint masks.

Run from this directory:

```sh
python3 rank-survivors.py --seconds 900 > rank-survivors.txt
```

The one900-second budget includes conditioning, table generation and joins. Completed comparisons print all57 running ceilings indexed by stable-pair budgets8..64. A timeout supplies no ceiling for unfinished comparisons. Small-market maxima and the finite-degree theorem remain the inputs of the underlying computation. No novelty claim is made.

The four upper bounds are 281, 298, 302 and 302, in increasing order of rank. Ranks below five have upper bound 266 and ranks at least nine have upper bound 268 by the separate cut-chain enumeration. Taking the maximum therefore gives an unrestricted upper bound of 302. [Full output](rank-survivors.txt).

## Frozen unfiltered pass

The first exact-survivor pass completed in381.04 seconds, with ceilings281,298,302,302 at exact ranks5,6,7,8. Its source and complete per-budget output are preserved as `rank-survivors-unfiltered.py` and `rank-survivors-unfiltered.txt`; its original source/input hashes are in `rank-survivors-unfiltered-inputs.json`.

## Rank-preserving canonical-middle filter

The stronger pass may exclude a coefficient6 on either side opposite a coefficient at least4 on the complementary four-man group. This is a representative-selection argument after maximizing over **all cost splits**, not an upper bound on every original fixed split.

Suppose A has coefficient6 in one direction and its complement B has coefficient at least4 in the other. A's four-man two-unit history has two successive advances, both cost4. B has a first local advance. They can be interchanged across the cut: removing one A advance and adding one B advance preserves lattice rank. Their changed men are disjoint. A contrary causal dependency would lie inside their convex event interval, which contains only these two actor groups, contradicting generation by shared men. The resulting cut leaves A midway through its saturated four-man history, with exactly the two pending swaps on either side and coefficient3 in both directions.

Each direction therefore has an A-only cover. A mixed two-unit bin with coefficient at least4 would supply a distinct first cover intersecting that cover, impossible because distinct covers change disjoint men. Thus only B could have coefficient6, and its opposite is A with coefficient3. This one move removes every forbidden6/opposite≥4 combination. It preserves the two directional ranks and total parent cost; individual side costs may change and are reenumerated.

The optional `--grid-filter` applies this predicate only in the all-splits join maxima. An independent direct-ideal oracle checked38 archived Latin markets:822 cuts across462 rank classes, with164 violating cuts. Every rank class retained a nonviolating representative, and every violation admitted the prescribed one-step move to a representative having coefficient3 on A in both directions. These checks corroborate the proof; they are not a replacement for it.

```sh
python3 rank-survivors-check.py > rank-survivors-check.txt
python3 rank-survivors.py --seconds 900 --grid-filter \
  --cache rank-survivors-cache.local.json > rank-survivors-grid.local.txt
```

The checkpoint stores only numerical tables and per-key restrictions, with hashes of all relevant inputs. With the same default accepted caps and unchanged input files, `--resume-cache rank-survivors-cache.local.json` skips table generation. Checkpoints are version-specific; the sealed replay remains the evidence.
