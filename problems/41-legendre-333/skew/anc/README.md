# A skew sign word at length 333

A sign word is skew if it can be shifted to have +1 at zero and
opposite signs at every other pair of opposite indices. The overall
existence problem is open. This calculation tests the hypothesis
that one word is skew and the common correlation table is unchanged
by multiplying the lag by ten. A symmetry on the second sign word
is not assumed.

## Reproduce the computations

Use Python 3.10 or later with assertions enabled and a C++17 compiler.
Run from the directory containing this file. Set `CXX` to a compiler
path if needed. No external Python modules are required.

```sh
python3 -B verify.py --full --cache ../skew-cache
```

Start with your own empty cache. Repeat the same command to resume
the C++ jobs. The Python arithmetic runs anew. Without `--cache` the
job outputs are temporary. The key of each job includes the complete
C++ source, arguments and input. The checksums detect changes to a local
file. A cache from somebody else cannot establish an exclusion.

| Command after `python3 -B verify.py` | Coverage |
|---|---|
| `--only arithmetic` | Generate the first margins, check both catalogues of ideals and compare the two complete lists of first projections |
| `--only prior` | Check the coverage and tallies of the earlier calculation, including the actual signs at the last 30 matches |
| `--only prior --range 20 21` | Also recompute projected search number 20 |
| `--only prior --full` | Recompute all 281 earlier projection records and the six shared-action sign searches |
| `--only signs` | Search for lifts of each of the two second projections lacking the sign symmetry |
| No options | Arithmetic and signs, with the earlier records checked but their exhaustive searches omitted |

The archive contains the earlier `skew.json`, `skew.cpp`,
`skew_lift.cpp` and `check_skew.cpp`. In a repository checkout
the driver reads those same files from `../../evidence` and
`../../code`. The other checks are local to this directory.

## Why the second projection would have the symmetry

The class modulo 37 of an index is called its column. After the skew
word has been put at its center, a common change of column unit leaves
7,920 choices of its column sums. The two tests in `columns.py`
leave 492 after a cosine inequality and 227 after norm and valuation
conditions. The exact integer upper bounds on the number of possible
partners are attained, including 90 that violate the size bound.
Thus 219 first margins remain. Each centered word is counted separately
before applying the size bound. The 12 bounded partners lacking the
symmetry all occur for the same first margin, number 145 counting
from zero. This margin does not use the second character of order 37.

* `columns.json` lists the first margins with all their centered
  partners under the arithmetic bound. Thirteen integers mean the
  value at zero followed by values at the powers of 2, exponents
  0 through 11, with each repeated on its orbit under multiplication
  by 10. A list of 37 integers gives all positions in increasing order.
  `factors.json` supplies factors of all positive degree-six norms.
* `first.cpp` builds one triple at a time. `check_first.cpp` splits the
  six choices into halves and joins on the class sum. Both count
  42,473,427 initial choices. They give exactly the same 106,808 records
  after the Fourier test. A record includes 18 two-bit digits for the
  letters at the first six powers of 2, in order of residue modulo 3
  within each column. A digit d means 2d−3.
* `mixed.py` computes a degree-twelve determinant on each of 26,327
  orbits of the target power. `records.json` supplies a prime witness
  for the valuation test or a complete factorization, with recursive
  Lucas certificates. The empty exception list and generator history
  are unnecessary for the tests. `periods.py`, `characters.py` and
  `local_tests.py` supply the integer and finite-field computations.
  The independent generation used evaluation modulo a single large
  prime, different roots and an unpacked polynomial calculation.

| First applicable test on the 106,808 projections | Count |
|---|---:|
| Negative norm | 15 |
| Impossible valuation | 64,400 |
| No prime can move | 21,411 |
| First character of order 37 | 19,298 |
| Second character of order 37 | 1,495 |
| Character of order 19 | 189 |

## From the projections to every lag

The earlier joint calculation is used in two separate places.
Its length-111 search needs only a symmetry of the two projections
and skewness of the first. Its sign search assumes the symmetry
on both words. `prior.py` matches the old inputs to the new catalogue.
The 281 ordered records give 280 distinct cases after reversal of the
second word. The two orders of the same periodic example coincide
after this identification. Both earlier records are retained.
The two exact projected pairs supply the second words in `verify.py`.

In the new sign search, `moments.cpp` computes the first two moments
of the exceptional positions in triples over the field of three
elements. `direct.cpp` constructs the systems from ordinary integer
correlations of 333 signs and uses row elimination. Both omit the zero
vector of differences, which gives precisely the shared-action case.

| Second projection | Nonzero vectors | Consistent systems | Sign words passing all tests |
|---|---:|---:|---:|
| First | 531,440 | 0 | 0 |
| Second | 43,046,720 | 660 | 0 |

The direct program outputs all 660 actual sign words. `verify.py`
independently restores their length-111 projections and counts sign
differences by cyclic shifts of the negative support. At all 333
lags it compares the correlation to that at ten times the lag.
The first failures at lags 1 through 5 have counts 507, 122, 18,
12 and 1. Every word fails at least 214 comparisons. These are
failures of a necessary symmetry of one word's correlations.
The calculation needs no choice of the other 333 signs.

## The primitive frequency on its own

```sh
python3 -B reflection.py
python3 -B primitive.py
python3 -B spectrum.py
```

These checks use the Python standard library and no C++ jobs.
They concern the symmetry of one squared Fourier magnitude under
a change of frequency, before imposing any symmetry on the signs.

* `reflection.py` uses both signs at position one. It examines 262,144,
  262,144 and 4,456,448 assignments according as zero, one or two
  opposite pairs have absolute column sum nine. Only 40 pass the
  angle bound. They give two shapes under multiplication by a unit.
  One fails at the prime 73. For the other the program tries all
  4,047 possible nonempty sets of changes, then checks the rational
  bounds in the product argument for the empty set.
* `primitive.py` handles an order-nine action on the frequency.
  It checks the twelve pairs of row totals, assembles the 1,968
  possible patterns of mixed triples, and tests 56 survivors with
  the data in `primitive.json`. The 24-dimensional determinant is
  the square of the norm in the degree-twelve real field. Forty
  patterns fail at a conjugation-fixed prime. For the other sixteen
  the ideal of the second word must be fixed under the action of
  order three. The last step uses the actual uniform triples and
  the residue patterns of the row totals.

* `spectrum.py` checks small residue and orbit calculations,
  including the column sums printed for the two projected inputs.
  The degree argument in the article gives a conditional lower
  bound of 155 different powers across the two words.

These three programs are separate from `verify.py --full`.
For all claims in the article, run all three as well as that command.
