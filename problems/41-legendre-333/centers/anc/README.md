# Autocorrelations of the individual 37-point rows

Write a 333-point word at coordinates modulo 9 and 37. This directory
tests a condition on each row of the resulting array. It does not
assume a common multiplier of the two words.

* At length 37, a sign row has multiplier 10 up to translation if
  its autocorrelation is invariant under 10. The same implication
  holds if that invariance is only required modulo 5.
* In a putative normalized length-333 Legendre pair at least two
  of the eighteen rows fail invariance of their autocorrelation
  under 6 modulo 8.
* If every row has the first symmetry and each word uses at most
  two distinct centers, then both words have multiplier 10, with
  independent translations. The common-multiplier case itself
  remains open.

## Verification

Run `python3 -B audit_rows.py` here with Python 3.10 or later.
This regenerates all 446,355 classes with the first autocorrelation
symmetry modulo 8, checks an order-four counterexample, and recomputes
the cubic row sets and the short profiles. It checks sums, individual
examples and equivalences in the recorded results. To establish the
completeness of the remaining enumerations use

```sh
python3 -B audit_rows.py --full
```

This also runs the second field calculation, all 1,857,283,155
nonconstant binary necklaces up to sign, and both enumerations of
the 402,977 classes of length-nine projections with their center
tests. It requires a C++17 compiler with the GCC or Clang bit-count
and trailing-zero intrinsics. Assertions must be enabled.

Set `ROW_CACHE` to a private empty directory to retain completed
tasks across invocations. Use the same directory to resume a run.
The default is a temporary directory removed on exit. Each cached
result records a digest of its inputs and output. Delete or rename
the cache to force a fresh run. Only checks on fresh enumeration
verify the rejection of candidates omitted from the saved results.

## Record format

`rows.json` records three plain-text outputs. In `necklaces`, each
count gives minority weight, order, number of necklaces, number
admitting the multiplier and the histogram of the gcd of
the correlation differences divided by four, beginning at zero.
A bit in an example is a minority position. In `paired` the
totals give the smaller order-three spectral power, the count
up to independent dihedral actions, the count after simultaneous
decimation and the number of nonconstant center assignments.
The second calculation in `partitions` uses a different normalization.
The two exceptional assignments are checked after canonicalization
of the sums and centers together. Both use a sum divisible by three,
which is impossible when all rows admit multiplier 10.

## One word at a time

If the autocorrelation of a word in the pair is invariant under 10,
and at least eight of its nine row autocorrelations are invariant
under 10 modulo 5, then the word itself has multiplier 10 up to translation.
The hypothesis on the full autocorrelation is over the integers.

```sh
python3 -B single.py
python3 -B single.py --smoke
python3 -B single.py --full
```

The default test recomputes ranks and moment equations for the
303 nonconstant cases in `single.json`. Each record gives the
input (a flag for availability of a partner with sums prime to
three, the nine sums and the nine centers), two ranks, the counts
after the third and sixth moment choices, and two counts of direct
sign tests. The smoke test includes two small batches of both sign
searches. Full replay reconstructs both lists of 8,048 short words,
all 303 cases in two ways, and both complete sign searches. The
last two counts differ because `words.cpp` uses additional moments
when the sixth moments still leave choices of signs. Its counterpart
`check_words.cpp` goes straight to integer intersections.

## Independent translations of cubic rows

Run `python3 -B centered.py` to reconstruct the 160 sign pairs, check
the lags divisible by three, reconstruct the 17 classes used in the
displacement test, and check the best translation recorded for each
pair by both signed products and negative differences. The routine
also rules out all block shifts by matching at most eight further
lags. Run `python3 -B centered.py --smoke` for a subset with both
C++ block counters. The full replay uses

```sh
python3 -B centered.py --full --workers 2
```

This recomputes the two placement searches with different anchor rows,
both displacement searches, both tests of one or two varying blocks,
and both complete histograms of sign errors over the 299,865,760
translations. To keep completed ranges set `ROW_CACHE` before starting.
The two block programs agree on the entire histogram in each case.

* `centered.json` gives a profile number, 18 masks and counts passing
  successive initial segments of the lags with first coordinate one.
  The count at index zero is the number of translations before tests.
* In a centered mask, bit 12 indicates a positive sign at zero. Bit
  $i$ for $0\le i<12$ indicates positive signs at $2^i\{1,10,26\}$
  in the field of order 37. Within each word the rows are in natural
  order modulo nine.
* `traces.json` records the profile and representative, then counts
  at the trace test and after restoring the individual rotations.
  The only accepted displacements in each case are all zero.
* Each row of `blocks.json` starts with its zero-based index, the
  minimum number of failed nonzero lags, one minimizing shift per
  word and the multiplicity of this minimum. A shift $i+37j$ adds
  $0,i,j$ to the column indices of the three blocks in order.
  Next come the count passing all nonunit lags, the minimum number
  of failures there (333 if empty), the count also passing all proper
  compressions, and the number of solutions. The remaining entries
  count translations by the number of correct lags in the 111
  representatives with first coordinate 1, 2 or 4.

## Independent row centers

Use the cubic autocorrelation condition in the preceding section. For each
of the two profiles, the joint moment equations of orders one and two
modulo 37 give a finite set of centers. The following statements count
representatives after fixing the center at the first row of each word
and one common nonzero scale.

* With at most four distinct centers in each word there are 877 and
  914 representatives, respectively. Each count includes the zero
  vector treated by the centered search.
* With at most three centers in a specified word and arbitrary centers
  in the other, the four counts are 106,299, 105,783, 105,891 and
  105,525, ordered by profile and then by specified word. Together they
  contribute 423,450 cases beyond the preceding lists.

Run `python3 -B locations.py` to check the four-center lists and
recorded overlap counts. The option `--smoke` also checks one interval
from each of two methods for the three-center lists. Use
`python3 -B locations.py --full --workers 2` for both enumerations
in both cases. The second method for four centers tests all
336,687,481 scalings on its second side, including the single zero
case. The two methods for the other lists use different orders.
Each comparison is on the complete sorted 18-tuples. In
`locations.json`, each list description has a count, SHA-256 of
the concatenated sorted tuples (one byte per entry) and counts
by both numbers of distinct centers.

### Sign assignments with four centers

For the 1,789 nonzero four-center cases, the next three moments give
twelve independent equations on eighteen third moments. The two
sign searches agree on the counts and on the 23 pairs passing
every nonprincipal lag divisible by nine. Each pair fails at least
268 of the 332 nonzero lags.

Run `python3 -B assignments.py` to check the 23 sign pairs by direct
integer products and independently by negative-support intersections.
Add `--smoke` for small batches from both sign searches, or
`--full --workers 2` for both searches on the complete four-center
lists in `locations.json`. Use the full locations test above to
check their completeness.

In `four-lifts.json` each record gives the profile, a null side field,
the number of nonzero cases, a digest of their sorted centers and
a digest including the three counts per case. The latter uses the
18 center bytes followed by three little-endian 64-bit unsigned
integers for each case in order. The three counts are the accepted
third-moment tuples, their sign assignments, and the pairs passing
the within-row lag tests. The next field gives the total number of
free assignments and the sums of these three counts. The final two
fields are test inputs with their counts and the full list of
terminal pairs. Each such pair gives the centers, the number of
failed nonzero lags and eighteen masks. Here bit $j$ indicates a
negative sign in column $j$ after the shift.

### Three centers on one side, with the other side unrestricted

After removing cases already checked in the four-center search,
423,450 center vectors remain. The two sign searches agree on
244,041,948 lists of third moments. Restoring their signs gives
1,024,070,514 assignments. Of these, 6,112 pass all shifts divisible by
nine. Independent checks on every one of the 332 nonzero shifts
give at least 252 failures per pair.

Run the following commands for the additional cases.

```sh
python3 -B assignments.py --three
python3 -B assignments.py --three --smoke
python3 -B assignments.py --three --full --workers 2
```

The first command checks all 6,112 terminal pairs from
`three-lifts.json` against both lag calculations. The format follows
`four-lifts.json`, with side 0 for the first word and 1 for its partner.
The second command also exercises both search programs on a sample
from every list. The third recomputes the locations, checks the
overlap and reruns both sign searches on every additional case.
To reproduce the result with the stated unrestricted partner, include
the four-center and centered calculations above.

## Allowing the 180 exceptional rows

The one-word criterion also holds with the requirement on eight row
autocorrelations taken modulo 16. Keep invariance of the whole
autocorrelation over the integers. For any mixed use of moduli five
and sixteen one may use sixteen throughout by the length-37 result.

```sh
python3 -B defects.py
python3 -B defects.py --smoke
python3 -B defects.py --full --workers 2
```

The default check recomputes the 72 error vectors from the supplied
180 centered negative masks. It checks the disjoint ranges and the
placement counts from the recorded multiplicities. The smoke test
regenerates all 2,059 multisets up to field decimation, tests the
first range with both solvers and includes an invariant word as a
positive control. Full replay also regenerates the masks and both
lists of 22,853 short words, checks the complete census of error
patterns, and runs all 94 ranges with two different methods.

The `sizes` field of `defects.json` counts the short words by numbers
of entries of magnitude one and nine. The `types` field gives the
multiset sizes and numbers of exceptional rows of absolute sum nine.
Each multiset contributes its number of distinct orders at prescribed
positions after symmetry and the corresponding count including choices
of exceptional masks. The first six entries of a range key specify
these two sizes and half-open intervals of short words and multisets.
The next field gives the total number of eligible short words. Within
each record the seven counts are

1. placements of exceptional row errors
2. placements with choices of exceptional masks before the center tests
3. solutions of the first two moment equations with those errors
4. the subset in which all centers are zero
5. assignments through degree five
6. assignments also passing the sixth-moment step
7. complete sign words checked over the integers.

All 46,826,840 terminal trials fail the required symmetry. In a
degree-five assignment the nine labels are third moments for
regular rows, or 37 plus a centered negative mask for exceptional
rows. The digest uses the sorted records after reflecting at the
first nonzero center when it exceeds 18. Each record contains a
little-endian 16-bit word index, nine center bytes and nine
little-endian 64-bit labels. The full check compares the two lists
themselves as well as the recorded digest.

## Two centers per word

Assume that in each word the nine row centers take at most two
values. Check the row symmetry at 10 modulo five on twelve rows
and modulo sixteen on five further rows. Under those hypotheses
the full lag equations would force both words to have multiplier
10. This leaves the case with that multiplier open.

```sh
python3 -B two_centers.py
python3 -B two_centers.py --full --workers 2
```

The default check recomputes the totals, checks the ranges and
reruns both programs on three examples. One reaches actual signs.
The other two exercise the cases where all centers can be translated
to zero. For the full proof of coverage, also check the row lists
and error multisets as above and run both programs on all ranges.

The two approaches independently enumerate placements and distances.
They compare the 6,170 records before choosing masks and check the
first two moment equations on every record. One method uses ordinary
moments divided by factorials. The other expands the actual cyclic
polynomials at one. Of the cases with all centers zero, eight choices
force the one-word result and 112 fail the rule for rotations of
triples. No completion is left open there. In the other cases,
both programs reject all 6,338 remaining pairs of sign words at
a shift divisible by nine.

In `two-centers.json`, `pairs` and `hits` identify the ordered
list of pairs of row sums and the list of assignments of centers
and errors. Each line of `shapes` gives the number of exceptions,
the number of rows of absolute sum nine, eligible short pairs,
nonzero center directions at degree one, error placements, joint
assignments at degree two and those with all centers zero.

The 155 entries of `ranges` give the starting index, length,
twelve counters and a checksum of the detailed ordered records.
The first three counters are the numbers of sign pairs tested,
passing at multiples of nine, and passing everywhere. The next
three count the analytic cases, then the two types among them.
The final six count the calls to the first three linear systems
and the compatible coordinate assignments at those stages.
The two programs compare all levels separately on each record.
Checksums and sample runs do not establish the full enumeration.

## Inferring a multiplier from two blocks

Assume one sign word has multiplier 10, 121 or 211. Look at its partner.
Group the nine rows by their residue modulo three. At each of the 37
columns this gives three signs per group. Leave a triple blank when all
signs agree. Otherwise record the minority sign and its position.

Suppose in two groups the move from column $j$ to $10j$ about a common
field center preserves the blanks and minority signs, advancing the
positions by a fixed amount in each group. The two amounts may differ.
Then both full sign words have the same order-three multiplier.

Run both short, exact checks for this proof with Python 3.10 or later.

```sh
python3 -B blocks.py
python3 -B check_blocks.py
```

The first uses polynomial gcds and normalizes the signs and a field
decimation. The second uses the two projections given by the quadratic
character and keeps all signs and all decimations. It compares 46
possible pairs of residues with 36 choices in each of four cases.
Both programs check the 34,344 possibilities for the block sums.
These are tests used in the proof. They impose no symmetry requirement
on a search for an unrestricted pair.
