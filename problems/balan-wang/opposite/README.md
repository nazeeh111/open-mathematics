# How much can gains improve one-row determinant ratios?

This directory accompanies *Opposite row exchanges and optimal scaling of real frames*. The programs compute two quantities for a real array with $2m$ or $2m-1$ rows and $m$ columns. Supply integer row directions. Rational rows may be multiplied individually to clear denominators. Full spark means that every choice of $m$ rows gives a nonsingular square matrix.

| Quantity | Test |
| --- | --- |
| $\kappa_*$ | Choose positive row gains to minimize the largest ratio of two block volumes that differ in a single row. The program certifies the exact optimum, including matching gains. |
| $V$ | Pick two blocks covering every label. Exchange one label unique to each block. Maximize the ratio of the products of the two volumes after and before the swap. All gains cancel. |

Here volume means absolute determinant. Always $\sqrt V\le\kappa_*$. The [family calculation](family.py) proves the ratio between these two bounds can be arbitrarily large even in dimension four. For phase retrieval at $2m-1$ rows, $\kappa_*$ gives an upper bound $1/\kappa_*$ on the best possible stability at row cap one in the projective class. Optimizing this bound does not in general optimize the least singular value. The unrestricted exponential question remains open.

## A first example

Use Python 3.11 or later. Only the standard library is needed. Run from the directory containing `opposite/`, or from `anc/` in the extracted manuscript archive.

~~~sh
mkdir -p .runs
python3 -B -O opposite/solve.py orbits/unit/random-7.json .runs/ratios.json
python3 -B -O opposite/audit.py orbits/unit/random-7.json .runs/ratios.json
python3 -B -O opposite/family.py
~~~

For the supplied [seven-dimensional random example](../orbits/unit/random-7.json) the best maximum ratio is between 7191.119021655 and 7191.119021656. Covering exchanges give a lower bound between 760.942978011 and 760.942978012. The [stored certificate](records/random-7.json) proves both endpoints by rational comparisons. The search uses only the `rows` array in the input. Every computation uses zero-based row labels.

## Use your own array

Provide a JSON object with key `rows`, a rectangular list of nonzero integer vectors. This example uses an even number of rows.

~~~json
{"rows":[[1,0],[0,1],[2,-1],[1,1]]}
~~~

The search enumerates every square row block and rejects singular inputs. The work grows exponentially with the dimension. The graph that remains has one vertex per label and is small by comparison. Existing outputs with different contents are preserved.

## Read a certificate

A record has format `opposite-v1`. Each rational is a pair of positive integers giving its numerator and denominator.

* In a `cycle` of length $d$, an entry $[i,j,B]$ replaces label $i$ of block $B$ by label $j$. These directed labels form a closed walk. The blocks need not connect to one another. The product of their volume ratios is `power`, called $q$ here. Gains cancel around the cycle, so the optimum is at least $q^{1/d}$.
* The list `gains` gives $w_i$ with ordinary gain $w_i^{1/d}$. The checker proves $r^d w_j\le q w_i$ for every allowed exchange with original volume ratio $r$. These gains attain the cycle bound.
* The field `opposite` gives the two covering blocks and the labels exchanged. The field `value` is $V$. The independent checker tests this witness and proves no covering swap does better.

[solve.py](solve.py) computes determinants by integer elimination and uses maximum products of paths of bounded length. [audit.py](audit.py) expands along successive columns, tests the inequalities directly and scans the covering products with a different enumeration. It never invokes the optimizer. The cycle principle is due to Dadush, Huiberts, Natura and Végh. See the paper for references and the comparison theorem.

## Allow a prescribed sensor and reduce the rank

At the critical count one can check a different kind of swap. Fix the sensor to be exchanged. Let the two blocks share $m-1-\lfloor(m-1)/2\rfloor$ rows and leave some sensors unused. Project away the shared rows and drop the unused ones. The retained blocks are complementary in dimension $1+\lfloor(m-1)/2\rfloor$.

~~~sh
python3 -B -O opposite/middle.py orbits/unit/random-4.json .runs/edge.json --anchor 0
python3 -B -O opposite/check_middle.py orbits/unit/random-4.json .runs/edge.json
python3 -B -O opposite/middle.py --check
~~~

[middle.py](middle.py) finds the largest product ratio $W$ of this kind. With an anchor it also computes the maximum spread $T$ of the original single-exchange ratios against the anchor and gives squared gains that achieve an upper bound of $T$ on the imbalance. The comparison is $\sqrt W\le\kappa_*\le T\le W^2$. Without the anchor the extrema cover all labels. For even arrays the two nearest integral distances are allowed, omitting zero. The [middle table](middle.csv) lists square roots of the ratio without a prescribed label, with label zero, and of the unrestricted-distance spread against label zero. [check_middle.py](check_middle.py) independently checks a returned record.

## Choose the comparisons before seeing the matrix

For $m\ge3$ and $2m-1$ rows, [panel.py](panel.py) generates either of two fixed lists. Both depend only on the dimension, anchor and group count. Each entry compares two volume products. With $B=\binom{2m-1}{m}$ and $F$ the largest comparison in either orientation, the two-group list has fewer than $6B$ entries and gives $\sqrt F\le\kappa_*\le F^{20}$. Three groups use fewer than $12B$ entries and give exponent $12$. Every fixed list of such comparisons providing a power bound on all arrays needs at least $B/4$ entries. This count concerns comparisons. Enumerating the individual determinants still costs exponential work.

~~~sh
python3 -B -O opposite/panel.py --counts 7
python3 -B -O opposite/panel.py --list 4 --anchor 2
python3 -B -O opposite/panel.py orbits/unit/random-7.json .runs/fixed.json --groups 3
python3 -B -O opposite/check_panel.py orbits/unit/random-7.json .runs/fixed.json --exponent 12
python3 -B -O opposite/check_paper.py
~~~

Each output line of "list" has the anchor, the other exchanged label and the two contexts. For $m=7$ the [list comparison](panel.csv) gives 3,830 and 5,151 tests, out of 554,400 available for one anchor. The program caches the determinant table and keeps the selected tests and edges in memory. Use small dimensions.

[check_panel.py](check_panel.py) checks the lower witness and the upper bound by direct enumeration of all single exchanges. It reports the actual imbalance after the proposed gains, which can be much smaller than the general power estimate. It also gives a lower bound on every least singular value after applying those gains, making the columns orthonormal and dividing by the maximum row length. The verifier needs no assumption that the witness is best on the intended list. Use "panel.py --check" to recompute the fixed-list table. The exact optimization in "solve.py" can give a stronger result.

## Reproduce or resume

~~~sh
python3 -B -O -m unittest discover -s opposite
python3 -B -O opposite/bench.py --check
python3 -B -O opposite/audit.py
python3 -B -O opposite/bench.py --work .runs/ratios > .runs/rebuilt.csv
cmp .runs/rebuilt.csv opposite/results.csv
python3 -B -O opposite/family.py --array 1000 > .runs/seven.json
python3 -B -O opposite/solve.py .runs/seven.json .runs/seven-result.json
python3 -B -O opposite/audit.py .runs/seven.json .runs/seven-result.json
~~~

Reusing `--work` verifies completed records and resumes between arrays. To reproduce the exact tie choices of the search use a fresh directory. The [comparison](results.csv) uses thirteen integer arrays, including rounded Fourier and Paley directions, free designs and random examples. The gap columns enclose $\kappa_*/\sqrt V$. Equality and strictness are determined before rounding. The examples concern the stored integer rows.

[Opposite.lean](Opposite.lean) checks fourteen statements including the scalar step of the rectangle inequality, a determinant identity and the harmonic summation. Use the pinned Lean 4 project in [lean](../lean/). Run `lake build`, `lake build Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.LinearAlgebra.Matrix.Determinant.Basic` and `lake env lean ../opposite/Opposite.lean` there. [Middle.lean](Middle.lean) proves the prescribed-sensor comparison and converse for additive log weights. Run `lake env lean ../opposite/Middle.lean` from the same Lean directory. The matrix interpretation, sparse list construction, full covering theorem and program executions are outside these formalizations.
