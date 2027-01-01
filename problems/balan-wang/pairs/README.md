# Two blocks for every positive gain setting

Pick two square blocks before the sensor gains change. In the 47-sensor example the smaller of their volumes stays below **1/79,000** of the root mean square of all 16,123,801,841,550 block volumes. The winning block may change. A different pair gives an independent upper bound on phase retrieval stability.

The accompanying paper proves that for every sufficiently large full-spark array with $2m-1$ rows in dimension $m$, two blocks suffice for a volume bound of order $\exp(-c\sqrt m)$ relative to the root mean square. You can prescribe their common row. The exponential question for the least singular value remains open. Section 9 proves a polynomial search theorem. The experimental solver here uses a separate, faster search. Each returned bound can be checked directly.

Run these commands from the directory containing `pairs/`. In an extracted source archive start in `anc/`. The exact checkers use Python 3.11 or later and the standard library. Computing a new trial field and running all tests also require NumPy. The numerical versions used are in [requirements.txt](../requirements.txt).

## Three quick checks on one array

```sh
python3 -B -O pairs/certificate.py dispersion/large/mod-24.json \
  pairs/records/mod-24-23-volume.json --volume-below 1/79000
python3 -B -O pairs/certificate.py dispersion/large/mod-24.json \
  pairs/records/mod-24-1-omega.json --omega-below 1/29500
python3 -B -O pairs/signals.py dispersion/large/mod-24.json \
  pairs/witness/mod-24-1-omega.json --check
```

| Question | What the check proves |
| --- | --- |
| How small is one of two fixed volumes? | At all positive gains the smaller relative volume in the first pair is below $1/79{,}000$. Each volume is the absolute determinant of its block. The denominator is the root mean square across **all** blocks at those gains. |
| Can a right change of coordinates or new gains rescue the design? | For every positive diagonal $D$ and invertible right map $T$, writing $Y=DXT$, the score $\omega(Y)$ divided by the largest row length of $Y$ is less than $1/29{,}500$. This is a one-row replacement test from the second pair. |
| Can two actual signals be that hard to distinguish? | With the original rows scaled to length one, the [saved signals](witness/mod-24-1-omega.json) give identical magnitudes at 46 of 47 sensors. Their output distance divided by their signal distance up to sign is below $1/5{,}700{,}000$. |

The last test evaluates the readings directly without the block certificate. Its conclusion concerns these particular gains. It does not predict the average error of a reconstruction algorithm. Sensor 17 in the paper is label 16 in the file. All programs and records use **zero-based labels**.

## Search and resume

An input is a JSON object with `rows` containing a rectangular array of nonzero integer vectors of length $m\ge2$. Use $2m$ or $2m-1$ rows. To use rational data clear denominators first. The search assumes full spark, meaning every $m$-row block is invertible. The certificate only needs the four contributing determinants to be nonzero.

```sh
mkdir -p .runs
python3 -B -O pairs/find.py orbits/unit/random-4.json .runs/four.json --shared 0 --exact
python3 -B -O pairs/certificate.py orbits/unit/random-4.json .runs/four.json
python3 -B -O pairs/find.py orbits/unit/random-4.json .runs/edge.json --shared 0 --exact --objective omega
python3 -B -O pairs/certificate.py orbits/unit/random-4.json .runs/edge.json
python3 -B -O pairs/find.py dispersion/large/mod-16.json .runs/first.json \
  --work .runs/split16 --starts 2 --objective volume
python3 -B -O pairs/find.py dispersion/large/mod-16.json .runs/next.json \
  --work .runs/split16 --starts 4 --objective omega
python3 -B -O pairs/certificate.py dispersion/large/mod-16.json .runs/next.json
```

* For an odd row count `--shared` chooses the common row. It defaults to zero. Omit it for an even count, where the blocks are complementary.
* `--exact` enumerates every unordered split of at most 20 free labels and minimizes the product of the two absolute determinants. This optimizes the supremum of their relative geometric mean for that fixed common row. With `--exact --objective omega` the search instead checks every opposite exchange across those splits, so it finds the smallest exchange upper bound at this common row. Neither search optimizes the underlying measurement design.
* The faster default path starts with a split obtained from conditional averages. Each subsequent start samples a split with a repeatable integer seed. Both selectors first lower the volume product, using up to `--steps` opposite swaps per start (default 12). At each final split a search over all cross-block swaps chooses the best exchange bound there. The option `--objective volume` chooses the smallest final volume product and `--objective omega` the strongest final exchange certificate. Without `--exact`, both objectives examine only swaps incident to the splits visited.
* `--work` saves the trial field and the completed starts. Reusing the directory with the same input, common label, step count and search type checks existing starts before using them. Resume checks the certificate and the best swap for each saved split. It trusts the saved choice of split. Use a fresh work directory to reproduce the search trajectory. Exhaustive mode recomputes its optimum. Increasing the start count uses existing work. Changing the selector can use the same starts. Choose different result filenames for different answers. A new file is installed atomically. Existing different contents are preserved.
* Weights are a trial field for proving a statement over **all** positive gains. Their values can differ slightly with the numerical solver. The replay below regenerates the published records using the saved trial weights. If a proposed field has too large a residual the checker rejects it.

**Why specify the objective?** In the nine-sensor test in [test_pairs.py](test_pairs.py), the split minimizing the volume product gives an exchange bound of $1/35$. Checking all exchanges gives $1/36$. Both calculations use the same exact trial field. These are upper bounds on stability. The two objectives can choose different splits even when both searches are exhaustive.

For a custom physical array, `signals.py` also accepts `--settings settings.json`. Give an integer nonsingular `map` for the right multiplication, a list of positive integer `squared_gains`, or both. The default map is the identity. Without `squared_gains` each transformed row is normalized to unit length. With them, apply their square roots to the transformed rows and then one common factor so the maximum row norm is one. Pass the same settings when checking. This command pair works on $2m-1$ rows.

```sh
python3 -B -O pairs/signals.py orbits/unit/random-4.json .runs/four.json --write .runs/signals.json
python3 -B -O pairs/signals.py orbits/unit/random-4.json .runs/signals.json --check
```

## What is in the certificate?

The format is `critical-pair-v1`. The first block is the sorted label list `first`. The other block contains all remaining rows and, in the odd case, the label `shared`. In the even case `shared` is `null`. The two labels `exchange` trade places. The positive integer `weights` are squared gains for the trial field, with the common one set to one.

Let $a_B,a_C$ be the two absolute determinants before the swap and $a_{B'},a_{C'}$ the two after it. Under independent row gains the two products pick up identical factors. Any common invertible column transformation also cancels. Let $V$ be the larger product divided by the smaller. At least one single exchange, taken in the improving direction, has ratio at least $\sqrt V$. Cramer's rule gives $\omega(Y)/R(Y)\le1/\sqrt V$ for the largest row length $R(Y)$. No trial-field optimality assumption is needed.

The volume bound uses a different comparison. Among blocks through the shared row, the checker computes the total squared volume and the marginal probability of each free label by deleting that row from a Gram sum. The target probabilities are $1/2$. The tangent bound in log weights, together with the gap estimate in Proposition 10.1, controls the cost of any residual. [certificate.py](certificate.py) uses integers and fractions, including integer tests for rounding roots upward.

[dualcheck.py](dualcheck.py) uses exterior products for the smaller arrays, and a characteristic polynomial recursion with a two-label inclusion identity for the larger ones. It independently evaluates the signal pairs by the sum and difference formula. Both verifiers check finite data. The estimates for unbounded dimensions are proved in the paper.

## Reproduce the experiments

```sh
mkdir -p .runs
python3 -B -O -m unittest discover -s pairs
python3 -B -O pairs/measure.py > .runs/results.csv
cmp .runs/results.csv pairs/results.csv
python3 -B -O pairs/dualcheck.py
python3 -B -O pairs/check_tables.py
python3 -B -O pairs/slots.py 1021 401
```

The [23 rows](results.csv) cover thirteen smaller inputs and ten searches on three larger modular examples. The two selectors can agree. The two columns for the geometric mean enclose its worst value over all positive gains. The exchange column bounds the stability score at maximum row norm one throughout the projective class. The last column is for the saved signal pair at **unit row lengths**. The displayed decimals are outward bounds. The direct signal column can be checked on its own.

For full regeneration run `python3 -B -O pairs/measure.py --rebuild .runs/rebuilt` in a fresh directory. Rerun it there to resume. Use `--array mod-16` for a smaller replay. The output records are under `.runs/rebuilt/`, signals under `.runs/rebuilt/witness/` and completed starts under `.runs/rebuilt/progress/`. Compare the printed CSV to `results.csv` for a full replay.

[slots.py](slots.py) constructs the exact inclusion distribution in Lemma 8.1, before a matrix is given. The example above gives 99 slots on 1,021 labels and two disjoint distinguished slots of size 401. Add `--json` to print every label and integer mass. The choice of a permutation and a replacement pair in the asymptotic proof is a separate step.

[Pairs.lean](Pairs.lean) checks sixteen finite lemmas. Use the pinned Lean 4 and Mathlib versions in [lean](../lean/). From that directory run `lake build` and `lake env lean ../pairs/Pairs.lean`. The analytic estimates, asymptotic conclusions and Python calculations are outside this formalization.
