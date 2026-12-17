# Matching first and second marks in codes for the seven-cycle

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive with inputs and checkers](arxiv.tar.gz) · [Credits](NOTICE.md)

**$\Theta(C_7)>3.258851323302$**. In the [stationary construction](../marks/) a child writes parts of its codewords into reserved positions at its parent. The [first matching construction](https://github.com/nazeeh111/open-mathematics/tree/2dbc72fe72f431d347897fce7f77af1ce68d4137/problems/40-shannon-capacity-c7/matching) lets the children use first marks in one batch and second marks in the preceding batch. This delay ensures that the location of the second mark can be compared after the first words agree.

Here a block can offer places to its children while using places at its parent. An instruction at a mark either selects a pool for an offered place or requests a joint word. Parts of that word can occupy private intervals in the requesting copy. The [separation proof](construction.tex) explains why assignments with opposite roles must use a common code in common physical positions. The [counting proof](count.tex) includes all 1,650 letters per copy, including the 1,350 letters reserved for private entries. Unused letters in those intervals are free.

| Request rule | Pools per width | Types | Signatures | Strict lower bound |
|---|---:|---:|---:|---:|
| [Right, by rank](plan.json) | 1 | 18 | 139 | 3.258850315248 |
| [Right, by slot](slots-plan.json) | 1 | 18 | 139 | 3.258850409347 |
| [Right, by slot](labels-plan.json) | 2 | 36 | 295 | 3.258850451860 |
| [Both sides, with private entries](both-plan.json) | 2 | 36 | 333 | 3.258851288707 |
| [Revised probabilities and assignments](tuned-plan.json) | 2 | 36 | 299 | **3.258851323302** |

The [finite parameters](count.tex) determine a length $d$ and a code of size $M=\lfloor 3.258851323302^d\rfloor+1$ in Corollary 6.2, using the revised total and proportions in equations (7) and (13). The [integer comparisons](integer.tex) give $M^e>K^d$ against the preceding witnesses, the finite realization of Mira’s threshold in [the stationary paper](../marks/main.pdf), the [18 earlier counts](../marks/comparisons.json) and [Liu's count](../data/liu.json) at length 700. The witness at length $d$ is implicit. These calculations prove a strict capacity lower bound. The all-powers upper bound remains Lovász’s.

## Verification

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
```

The [first computation](bilateral.py) checks the required pairs and solves 36 linear equations by integer elimination. It recovers the [counts](both-totals.json). The [second computation](../audit/bilateral.py) rebuilds the input using translates of binary cubes, tests the comparisons directly in C and checks every balance by substitution. The checks cover 63,369,790 side-product pairs, 695 comparisons at unions and 12,875,466 required pairs on each side, as well as the products within the joint codes.

The [third computation](../audit/spread.py) expands each block before multiplying. For the first two-sided certificate it counts 9,858,440 positive alternatives, with repeated parent types in at least one block in 4,189,168 of them. It also checks the finite estimates by rational arithmetic. All three give the same minimum over 333 gain floors, $33551350466739013097355521$ in units of $10^{-35}$. The SHA-256 digest of the 29,210-bit total $Z$, serialized by `hex(Z)` in ASCII without a newline, is `b02c32a0d5429926e13af5e002bd2ce2997e8bbcd908b2f071641dbf52d25ba2`.

The [revised counts](tuned-totals.json) give 299 positive signatures and 9,923,726 positive alternatives. There are 1,354,688 with a repeated parent type in at least one block. The least of the 299 gain floors is $34145986978478214110012666$, attained at the empty signature. The total has 27,888 bits, with SHA-256 `efa6ad36cf6bc828b51026a4198fe1ac093f72b69a90d10ce16e6cec04407a89` in the same format.

The repository also supplies a [table-only replay](../audit/two_sides.py) and [small matching tests](../audit/schedule.py) written during a separate Codex review. Run `python3 -IB audit/two_sides.py`, `python3 -IB audit/two_sides.py --tuned` and `python3 -IB audit/schedule.py` from the parent problem directory. The latter tests cover 69,120 permutations, 12,607 signature profiles and all 102,080 pairs in two small schedules. They supplement the proof for arbitrary heights and batch sizes.

The [Lean 4 replay](../lean/Matching.md) starts from the expanded sums. It covers [358 arithmetic statements](../lean/tuned-audit.json) for the strongest schedule and [392](../lean/both-audit.json) for the first two-sided schedule, all without axiom dependencies. The matching and counting arguments remain in the paper.

## Search

The [resumable numerical search](optimize.py) uses NumPy and SciPy. It starts from the certified policies, groups physical marks by the comparisons requiring equal instructions and evaluates lists with up to three partner entries. A linear program estimates the best instructions and their proportions. A nonlinear solve then balances the types and updates the prices. Run from the parent problem directory.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B matching/optimize.py .work/tune --keep 20 --rounds 6 --emit
python3 -B matching/optimize.py .work/tune --keep 20 --rounds 25 --emit
```

The second run loads completed rounds and extends the same search. In the recorded run, round 23 with numbering from zero gave `tuned-plan.json`. To search from that point in a new directory, add `--seed matching/tuned-plan.json`. The input stamps protect earlier work if the seed, table, search code or shortlist size changes. The final line identifies the proposed plan. Floating-point results can vary across platforms. Only exact checks certify a proposal. For example, for a trial file named `trial-0005.json`, use a fresh totals path.

```sh
trial=.work/tune/trial-0005.json
totals=.work/tune/check-0005.json
python3 -B matching/bilateral.py --plan "$trial" --save "$totals"
python3 -IB audit/bilateral.py ./allpairs ./bilateral "$trial" "$totals"
python3 -IB audit/spread.py --plan "$trial" --claim "$totals"
```

The [earlier numerical search](search.py) and the programs `labels.py`, `slots.py` and `check.py` remain available for the first three rows of the table. The separate [permutation tests](../audit/place.py) check the probability and multinomial formulas on small instances. See [Lean coverage](../lean/Matching.md) for the formal arithmetic and the parts of the argument that remain outside Lean.
