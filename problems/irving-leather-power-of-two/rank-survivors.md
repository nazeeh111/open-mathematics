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
