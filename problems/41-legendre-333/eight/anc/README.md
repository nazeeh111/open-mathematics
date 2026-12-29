# Two calculations for the length-333 Legendre pair problem

The unrestricted problem remains open. A sign word has 333 entries,
each equal to 1 or −1. Its length-37 margin is the list of sums in
the 37 residue classes. A comparison at distance eight means the
words disagree in exactly eight places after the chosen alignment.

## Unit sum at length 37

Suppose the half-sum of the two margins is 1 at a single position
and zero elsewhere. The half-difference is then three times the
quadratic character modulo 37, up to sign and a common translation.
In this case the half-sum at length 111 must have sum of absolute
values **at least eleven**. This implies at least eleven agreements
of the actual signs in that alignment. No multiplier is assumed.

Run the independent checker from this directory with Python 3.10
or later, with assertions enabled. No external packages are needed.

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
