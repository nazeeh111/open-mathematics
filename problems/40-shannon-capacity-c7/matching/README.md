# Matching first and second marks in codes for the seven-cycle

[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive and input data](arxiv.tar.gz) · [Credits](NOTICE.md)

The construction gives **$\Theta(C_7)>3.258850451860$**. The [stationary construction](../marks/) lets children fill first marks at their parent. The [first version](https://github.com/nazeeh111/open-mathematics/tree/2dbc72fe72f431d347897fce7f77af1ce68d4137/problems/40-shannon-capacity-c7/matching) pairs the first marks of one batch with the second marks of the preceding batch. By that time a comparison with no separating coordinate has already forced agreement of the first words in the preceding batch.

The [new rule](construction.tex) assigns each right request by its physical slot. Two rows can therefore use a common slot for a separating comparison even if the mark is first in one row and second in the other. This change releases 3,498 more positions in the right tables. On the left, two pools for each width let children request different proportions of the two roles. For every comparison that needs a left mark, the slot and pool must agree through the first change of role.

| Right requests | Left pools | Types | Signatures | Strict threshold |
|---|---|---:|---:|---:|
| [By rank](plan.json) | One per width | 18 | 139 | 3.258850315248 |
| [By slot](slots-plan.json) | One per width | 18 | 139 | 3.258850409347 |
| [By slot](labels-plan.json) | Two per width | 36 | 295 | **3.258850451860** |

The [counting proof](count.tex) constructs a finite length $d$ and size $M=\lfloor 3.258850451860^d\rfloor+1$ and proves separation of all implicit words. The integer comparison $M^e>K^d$ holds against the preceding witnesses, the realization of Mira’s threshold in [the stationary paper](../marks/main.pdf), and [18 earlier counts](../marks/comparisons.json) at length 700. The 300-coordinate block is one component of a much longer code.

## Verification

Run these commands from the parent problem directory or the archived `anc` directory with Python 3.11 or later and a C11 compiler.

```sh
python3 -B matching/labels.py
cc -O3 -std=c11 audit/allpairs.c -o allpairs
cc -O3 -std=c11 audit/conditional.c -o conditional
python3 -IB audit/labels.py ./allpairs ./conditional
python3 -IB audit/expanded.py
```

The [first computation](labels.py) solves 36 linear equations by integer elimination and checks [the proposed counts](labels-totals.json). The [second computation](../audit/labels.py) rebuilds the input by translated binary cubes and checks the counts by substitution. Both verify required pairs including those with conditional witnesses. The [third computation](../audit/expanded.py) expands all 1,109,113 positive alternatives, counts each repeated request and checks the end estimates by rational arithmetic. It supplements the two geometric checks.

All three give the same minimum among 295 gain floors, $21387750753682559853498514$ in units of $10^{-35}$. The SHA-256 of the total $Z$, serialized by `hex(Z)` in ASCII without a newline, is `ca049afc900cbf24aa97b51f71021ef91a9eef76debd6a8aaa5cb18cb6490db0`. The [integer calculation](integer.tex) explains the representation and why the contributions of all joint words are integral after scaling. Substitute `slots.py` or `check.py` for the first command and `slots.py` or `matching.py`, respectively, for the second Python program to replay the preceding two versions.

## Search

The repository includes [the numerical search](search.py). It starts at the one-pool physical-slot certificate. It uses each required comparison to determine which positions must receive the same label or policy. It prices the two roles separately, divides left classes by relative role weight, and screens all two-, three- and four-entry lists. A linear program selects choices subject to estimated pool sizes. A nonlinear solve updates the type counts and prices.

Use a Python environment with NumPy and SciPy. The following commands write to a new directory and resume the same search from five completed rounds.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B matching/search.py .work/pools --rounds 5
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B matching/search.py .work/pools --rounds 10
python3 -B matching/labels.py --plan .work/pools/proposal-009.json --save .work/pools/totals.json
python3 -IB audit/labels.py ./allpairs ./conditional .work/pools/proposal-009.json .work/pools/totals.json
```

Each round saves its policy, prices, estimated score and price correction. Floating-point selection can vary by solver and platform. Only the exact computations certify a proposal. The repository also includes `python3 -IB audit/place.py` for small tests of the probability and multinomial formulas. The [Lean arithmetic replay](../lean/Matching.md) covers 333 statements with no axiom dependencies, starting at the expanded integer table. The full tree argument uses induction and has not been fully formalized.
