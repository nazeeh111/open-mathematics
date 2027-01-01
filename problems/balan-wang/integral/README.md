# Integer arrays with an exact largest determinant

Can we prescribe the largest volume, keep a unit volume, and still have every square block invertible? The [paper](../integral.pdf) gives a construction and a bound on the possible number of vectors. It addresses [Kriepke, Kyureghyan and Schymura, Question 3.4](https://arxiv.org/pdf/2309.03772#page=12).

**Conventions.** Files store one vector per row. The paper displays the same vectors as columns. The rank is $r$, the number of vectors is $n$, and the height $\Delta$ is the largest absolute determinant of any $r$ of them. Each of the nine stored arrays has a determinant of absolute value one and another of absolute value $\Delta$. All others are nonzero. The primitive height is the height divided by the greatest common divisor of the absolute determinants.

## Start with eight vectors

Use Python 3.11 or newer and only the standard library. Run in the directory containing `integral/`, or in the extracted archive's `anc/` directory.

~~~sh
mkdir -p .runs
python3 -B -O integral/construct.py 3 101 .runs/eight.json --base 4 --prime 7
python3 -B -O integral/audit.py .runs/eight.json --all
~~~

You should see 56 nonsingular triples, minimum absolute determinant 1, maximum 101 and gcd 1. The maximum squared length in coordinates of the first three vectors is $7574/101^2$ among the five remaining vectors. Compare the [stored file](records/r3-h101.json).

## Supply a rank and height

~~~sh
python3 -B -O integral/construct.py 4 1000000000 .runs/billion.json
python3 -B -O integral/audit.py .runs/billion.json
python3 -B -O integral/audit.py integral/records/r6-h10000000000002027.json
~~~

The default base and prime search uses sufficient conditions in the paper. For fixed rank these conditions work for all sufficiently large heights. A failed search at small height proves nothing about existence. Set both `--base` and `--prime` to try other parameters as in the first example. The constructor checks the actual column lengths in the chosen coordinates. Output size grows with the prime. Use manageable parameters.

[The checker](audit.py) does not call the construction. It proves every block nonsingular by checking a finite-field moment curve, then proves the real volume bound by coordinates and Hadamard's inequality. With `--all` it also expands every block using fraction-free elimination. The largest example has 185,250,786 blocks, so omit `--all` there. For a general integer array outside this family, call `audit.stats(rows)` in Python for exhaustive enumeration. It rejects a singular block. Its return values are the number of blocks, minimum and maximum absolute determinants, and gcd.

## Check all 185,250,786 determinants directly

An optional second calculation uses a C++17 compiler with signed 128-bit integers. Run from the same directory.

~~~sh
python3 -B -O integral/scan_six.py
~~~

[The driver](scan_six.py) first compares small examples with direct elimination, including repeated rows. [The enumerator](all_six.cpp) expands each six-by-six determinant into twenty products of complementary three-by-three minors. Entries of the stored array have absolute value at most 1,000. The sum of absolute values before cancellation is at most $720\cdot 1000^6<2^{70}$. The full scan finds zero singular blocks, 192 unit determinants in absolute value and a unique largest absolute determinant of 10,000,000,000,002,027.

## Reproduce the paper

~~~sh
python3 -B -O -m unittest discover -s integral
python3 -B -O integral/examples.py --check
python3 -B -O integral/examples.py --work .runs/height > .runs/examples.csv
cmp .runs/examples.csv integral/examples.csv
python3 -B -O integral/bounds.py 24 47
python3 -B -O integral/bounds.py --check
python3 -B -O integral/directions.py
python3 -B -O integral/check_paper.py
~~~

* [examples.py](examples.py) checks the [records](examples.csv). Reusing the work directory rechecks completed arrays and resumes between them. Only the last array skips the additional exhaustive enumeration. The squared norm in the certificate is the peak numerator divided by the height squared.
* [bounds.py](bounds.py) gives two rigorous lower bounds on primitive height for **every** full-spark integer array of the specified dimensions. The [table](bounds.csv) uses finite inequalities and rational arithmetic. The sphere-packing limit in the paper is separate.
* [directions.py](directions.py) checks the small-axis part of the sharp estimate on the first two successive minima. A recurrence covers all subsets of the 29 possible positive pairs. An independent ordering calculation checks the 116 distinct supports in the sweep.
* [Agree.lean](Agree.lean) proves the finite bound on the number of integer words that fit in the translated ball. It includes the unit-interval kernel estimate and both agreement counts. [MinorHeight.lean](MinorHeight.lean) checks selected angular and packing estimates. From [lean](../lean/), run `lake build`, `lake env lean ../integral/Agree.lean` and `lake env lean ../integral/MinorHeight.lean`. The full lattice and construction theorems have written proofs.

## Why this matters for phase retrieval

Every integer direction set has a large primitive determinant at the critical count in high dimension. This rules out using uniformly small primitive determinants to obtain a subexponential family. Real stability depends on how determinants compare when a single row changes. A lower bound on the largest determinant alone cannot force that ratio to be large. The unrestricted Balan–Wang conjecture remains open.
