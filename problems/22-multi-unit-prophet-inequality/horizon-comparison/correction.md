# A correction to the second rectangle program

The second program used to read some entries to the left of its grid
before setting them. This invalidates that implementation as an
independent verification of the cost bound. The first program fills
the extension in time. The [new paper](comparison.pdf) supplies
the [repaired program](anc/alternate/rect.cpp) and a
[local regression test](anc/alternate/edge.py).

## Why a small height matters

At a fixed pass count, the exact function of position is
nondecreasing. The value at the left endpoint is an upper bound
everywhere to its left. Starting the column with zeros and filling
in that constant extension **after** computing the column is too
late. When we calculate the next few positions, interpolation can
already refer to that extension. A zero there can give a lower value
than the recurrence permits. Nothing about the final margin checks
this intermediate step.

For example, take line 4444 of [the input](../uniform-lower-bound/anc/rectangles.txt).
Its selection budgets are 142 to 157 and its pass budgets are 59 and
60. In the larger pass budget the left index is $-126$. At index
$-125$ two entries used with positive weights are $-127$ and $-128$.
On the twelfth column both should read the boundary height 3. Both
read 0 in the old program. The local upper estimate was 1, where the
corrected recursion gives 4. All these heights are in units of
$2^{-29}$.

There is also a direct test of the underlying mathematics. Start the
thirteenth column at $y=13-128/15$. Choose the available free action
$p=843165675/2^{30}$ and count just the path of thirteen passes.
Starting at $y$, the following are lower bounds on the successive
states in units of $1/3000$.

```
13400 12151 10946 9785 8668 7595 6567
 5584  4645  3752 2904 2103 1349  645
```

For each successive pair $y,z$ in ordinary units, put
$w=(y-(1-p)(1+z))/p$. We have $w>0$ and
$(w/60)^{60}\ge(z/59)^{59}$. Since the exact pass state solves
$y=p\,60(z/59)^{59/60}+(1-p)(1+z)$, an increasing function of $z$,
its actual value is at least the displayed lower bound. Consequently
the exact payoff here is at least $(1-p)^{13}(645/3000)>0$.
The zero read on that column cannot be an upper bound. The final
value on line 4444 happens to agree in the two implementations of
this step.

## Effect on the proof

The repair copies the current left endpoint **immediately** after
computing it, including the case in which it is zero. No other
arithmetic or plan has changed. The [previous second program](../uniform-lower-bound/anc/alternate/rect.cpp)
and the [older copy](../monotonicity/audit/rect.cpp) are kept as
historical evidence. Both have SHA-256
`823429346cdab75831db0ea0c5e1739adc2aa352700dfc23849b7e0652ba22df`.
Do not use either for the second calculation.

All 21,118 plans were recomputed from their inputs using the corrected
code. [323 upper bounds](verified/changed.tsv) increased by one to
four units of $2^{-29}$. The other 20,795 final entries agreed.
No fee changed. The [new results](verified/second-rows.txt)
pass both the scalar and coverage tests, together with the
[unchanged continuous results](../uniform-lower-bound/verified/second-regions.txt).
Each final height and fee is recorded in units of $2^{-46}$.
The least lower bound among changed rows is above $0.0025149808$
at line 20630. The least over the whole second calculation remains
above $0.0025002721$ at line 4444. The separate first calculation
gives a lower bound above $0.002500096$ at the same line.
Each is sufficient for the required $1/400$. These are lower bounds
on the normalized saving, not estimates of the best possible constant.

## Reproduction

From this directory, run

```sh
python3 -I -B anc/alternate/edge.py ../uniform-lower-bound/anc/rectangles.txt
python3 -I -B audit/changes.py
```

The first command instruments and runs the local calculation and
checks the positive path using exact powers. The second compares all
archived heights and uses a separate enclosure of each square root
with 140 binary places. To recompute the heights from their inputs,
extract the [new archive](arxiv.tar.gz) into an empty directory and
run `sh anc/replay.sh` there. Its two final rectangle output files
can be compared byte for byte with the
[first](../uniform-lower-bound/verified/rows.txt) and
[corrected second](verified/second-rows.txt) records. The local test
in the extracted directory takes no arguments.

These tests concern the external part of the proof. No Lean theorem
depends on either version of this program.
