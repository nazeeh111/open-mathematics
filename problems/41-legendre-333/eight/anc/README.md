# Eight disagreements in the length-333 Legendre pair problem

The unrestricted question remains open. These programs test two
consequences of the sign equations. They require no symmetry on the
two words. A *margin* at length 37 or 111 is the list of sums in
the residue classes for that length. An *alignment* fixes a relative
shift and chooses whether to read one word backwards.

## Why the list has fourteen rows

From this directory, use Python 3.10 or later with assertions enabled.
The independent arithmetic check uses only the standard library.

```sh
python3 -B smaller.py
python3 -B census.py --data
python3 -B census.py --full --cache ../census-cache --workers 2
```

The smaller test replays the obstructions through six disagreements.
It checks the two files `separation.json` and `distance-six.json` in the
archive, or reads the same files from the repository's evidence
directory. The census uses 64 files of signed multisets and three
prime lists. The 67 compressed files are stored once, inside the
source bundle. The repository driver can read that archive directly.
From the extracted bundle it uses the files in this directory.
The option `--source PATH` selects a directory of these files or a
source archive explicitly.

A fresh check starts with an empty private cache. Reusing that cache
resumes the completed parts. Without `--cache` the driver uses a
temporary directory. A cache from someone else cannot certify an
exclusion. Use `--data` for file integrity alone, `--parts 0 1` for the
first two sections alone, or `--primes` for the prime lists alone.
The full run verifies the prime membership of every factor used and
the coverage of all marked positions. The part and prime tests alone
do not prove the count.

| Result | Count |
|---|---:|
| Normalized choices with one positive site at 0 and one negative site at 1 | 56,406,211 |
| Classes after affine maps and exchange | 2,096,144 |
| Even half-difference | 181 |
| Coprime divisor test | 1,507,057 |
| Conjugation-fixed primes | 18,880 |
| Character of order 37 | 522,735 |
| Classes reaching the vector test | 47,291 |
| Divisor choices for the vector test | 101,142 |
| Margin pairs recovered and verified at all 37 lags | 14 |

In `casesXX.txt.xz` the first eight characters are the column labels,
using `0123456789abcdefghijklmnopqrstuvwxyz_`. The first four are
positive. The last four are negative. The tags `E`, `U`, `G` and
`F` are described in `arithmetic.py`. The optional data following a
vertical bar include integer vectors and any paired nonlinear factors.
In `primesXX.txt.xz` each line gives a witness and indices of already
proved primes, with repetitions. The list begins with the primes
through 100,000 in increasing order. The first index is zero.

## Unit sum at length 37

Suppose the half-sum of the two margins is 1 at a single position
and zero elsewhere. The half-difference is then three times the
quadratic character modulo 37, up to sign and a common translation.
In this case the half-sum at length 111 must have sum of absolute
values **at least eleven**. This implies at least eleven agreements
of the actual signs in that alignment. No multiplier is assumed.

```sh
python3 -B units.py
```

It rebuilds the three sets of noncentral cases, the possible row
sums and each degree-36 norm. It checks divisibility, prime
certificates, admissible choices of prime ideals and, where needed,
the integer vector inequality. The central cases also use the
root-of-unity argument in the paper.

| Mass at length 111 | Classes | Choices requiring a vector | Smallest positive gap |
|---:|---:|---:|---:|
| 5 | 4 | 2 | 9,486 |
| 7 | 14 | 8 | 6,672 |
| 9 | 849 | 35 | 4,232 |

In `units.json`, each case begins with a sparse list of index and
value pairs, the norm and the first obstruction used. The remaining
entries depend on that obstruction. The functions `process`,
`pairs_for` and `check_vectors` in `units.py` specify the format.
Prime witnesses use the factors of the preceding integer with
multiplicities.

## Distances from the fourteen margins

```sh
python3 -B margins.py
```

This short check starts with the fourteen length-37 margin pairs
in `pairs.json`. Each row contains four positive and four negative
positions for the half-difference, the half-sum and the two minima
for the reversed orientation. The program tests every length-37
lag, distinguishes all fourteen classes under signed affine maps
of the half-difference and checks the stabilizers of the lag values
modulo three. It computes the two distance intervals in the paper.
This short check alone does not establish completeness of the list.

## Reflection modulo three

Suppose an actual sign pair differs at eight positions. At length
111 compare the first word's autocorrelation at shifts with residues
`(1,j)` and `(1,-j)` modulo 3 and 37. It cannot agree modulo three
for all 37 comparisons. The same holds for the other word.

Use a C++17 compiler and Python with assertions enabled. Set `CXX`
to select another compiler. These commands rerun the first margin
or all fourteen, respectively.

```sh
python3 -B reflection.py
python3 -B reflection.py --full --cache ../reflection-cache --workers 2
```

To replay just a range, use for instance `--parts 2 3 4`. Start with
an empty cache, then reuse it to resume. The two programs generate
the sparse arrays in different orders. The first solves for a
difference of two rows by symbolic correlation formulas. The
second uses ordinary cyclic lags with the positions numbered 0
through 110, and takes finite differences to build the equations.
They choose different coordinates, different elimination methods
and different ways of counting the energy.

The first code includes the row sum in its consistency test. In the
second code the 19 lag equations have rank 19. Their inconsistency
count is therefore zero by construction. This code checks the row
sums when it recovers the integer entries.

Each row of `reflection.json` reports the following counts in order.

| Count | Total |
|---|---:|
| Sparse arrays with a compatible row profile | 8,678 |
| Combinations with row totals | 17,356 |
| Rejected at an individual column | 1,821 |
| Inconsistent systems after the column test | 0 |
| Assignments to free residues | 19,408,082,968 |
| Residue arrays of correct energy | 5,723,917 |
| Integer arrays of correct energy and row totals | 968,873 |
| Arrays passing all lag equations | 0 |

A count of zero in a table does not by itself certify an exclusion.
The source is included to reproduce every range.

## Rational powers at order nine

```sh
python3 -B ninth.py
```

This independent calculation starts by assuming that the squared
Fourier magnitude at a primitive ninth root is rational. It lists
all 144 ordered pairs of length-nine margins meeting the lag and
distance tests. Sorting the three sums of the half-difference and
moving its unique zero to position 7 leaves eight displayed forms.
They yield 10,560 placements of the eight signed disagreements
above the fourteen margins and 184 different length-111 projections.
These are possibilities for further tests. The 325 common signs
are still unknown.

## Recovering and testing the actual disagreement sites

```sh
python3 -B weak.py
python3 -B sparse.py
python3 -B recover.py
python3 -B digits.py
python3 -B hybrids.py
```

* `weak.py` independently distributes the eight sites among the three
  rows over each column. It sorts the row totals and allows both orders
  in a tie, giving 11,118 records. Of these, ten survive the reflection
  congruence for the signed half-difference. The program checks the ten
  exclusions in `weak.json` using `retained.py` and `units.py`. Five
  fail at a conjugation-fixed prime, one by its residue degree, three
  by the relative norm and one by an ideal character.
* `sparse.py` checks the ninth-root exception by starting with the
  half-difference. Its 24 surviving pairs reduce to the same eight
  forms as in `ninth.py`.
* `recover.py` reconstructs the signed eight-site word from the exact
  squared Fourier magnitudes at orders 333 and 111. The input consists
  of two integer coefficient matrices. See `power` for the bases. The
  permitted ambiguity is translation, reversal and exchange of the
  two sign words. All 42 controls are synthetic placements. They do
  not assert the existence of any pair.
* `digits.py` uses just the primitive power at order 333 reduced modulo
  three. Its input is a six by thirty-six matrix in the same basis as
  `recover.py`. Its output includes the column unit needed to return
  to the original coordinates. The 417 synthetic tests cover every
  placement within the repeated column of each type. In 414 tests
  only one placement survives. The other three each return three
  placements, differing by the location of a constant triple. A single
  difference of correlations modulo three distinguishes all three.
  The tests check it and the alternative measurement at order 111.
* `hybrids.py` checks the unsigned column patterns and all choices of
  signs at the eight sites. It checks reflections of the rows modulo
  three, all decimations of the column correlations and the possible
  complementary pairs among the resulting words. Its function
  `recover(sites)` accepts eight distinct indices between 0 and 332.
  On a match it returns the table index, signed half-difference up to
  exchange, 37 sums of the half-sum, and its 333 required correlations.
  This is a necessary test. The 325 signs outside the given sites are
  still unknown.
