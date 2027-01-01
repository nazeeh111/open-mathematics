# Recovering signs on columns of nine positions

A column consists of the nine positions with the same remainder modulo 37. Suppose its entries are all equal. What would happen if we kept its location and erased the common sign?

A **record** keeps all signs in every nonconstant column and marks each erased column. Consider two such records. A **filling** assigns one sign to each erased column, using that sign at all nine positions. A filling passes the column test if its two lists of column sums both add to one and their combined periodic correlations are 650 at zero and −18 at each of the other 36 shifts.

* At most two fillings pass the column test. All passing fillings give the same combined autocorrelation at every shift on the original 333 positions.
* The examples in `signs.json` have two passing fillings each. Every example fails some original shifts.
* The two-filling bound for solutions, the six classes with four changes on one side, and preservation of the individual correlations in that case are earlier results. See [Multiplier descent and the limits of compression for Legendre pairs of length 333](../../paper.pdf), sections 27–29 and 45. These files give a new computation of the bounds and work directly with the erased signs, independently of any common symmetry.

**Existence at length 333 remains open.** No example here passes the full test.

## A decoder for actual signs

For two sequences of integer differences, run `python3 -B decode.py differences.json`. Supply a JSON array of two arrays of 333 integers, indexed from zero. For sign words a and b the entries are half the sign at i minus half the sign at i+37, read cyclically, first for a and then for b. The program returns all accepted pairs with a table of all 333 correlations, including shift zero. An empty list means those data have no solution.

The program starts at zero in each column and subtracts successive differences. If the walk closes, its nine values have a sum whose residue modulo nine is independent of the initial choice. Only a zero residue leaves a choice for the number of plus signs, either zero or nine. The column energy allows at most seven such choices in the two words together. The two required totals reduce this to at most 35 trials.

With no arguments, `decode.py` checks the six pairs and malformed or failing differences. Its diagnostic mode also keeps the failures of the original lag equations that pass the column test. This lets a reader see both fillings. The calculations use ordinary products and an independent count of directed differences between negative signs.

## Reproduce the two-filling bound

Use Python 3.10 or later with assertions enabled, and a C++17 compiler named `c++`. Run from this directory.

```sh
python3 -B corners.py
python3 -B averages.py
python3 -B decode.py
python3 -B records.py
python3 -B replay.py --smoke --cache /tmp/legendre-completion
```

The first command bounds the distance between fillings and treats the case where two choices on both sides would form a rectangle. The reflection certificates in `switches.json` come from the earlier proof. The second compares two enumerations of the averages in the four-column case and verifies the partner certificates. The third checks the decoder. The fourth regenerates the sets of inputs and checks both tables of counts, including the match between two different choices of representatives.

The short replay compiles four programs and checks 18 groups, including the three final modular tests in the repeated case. It is a test of the software. To rerun the complete enumerations use

```sh
python3 -B replay.py --all --cache /tmp/legendre-completion
```

The cache is optional. Choose your own empty writable directory on first use and reuse the same directory to resume. Use one process per cache. Completed groups have a checksum covering the recorded input key and result. The key depends on the input, the executable, the source, the compiler and the compilation options. The program also compares each result to the supplied record. With no cache option the temporary directory and executables are removed on exit.

For one interval, use for example `python3 -B replay.py --all --only directions --interval 0 10 --cache /tmp/legendre-directions`. Intervals include the left endpoint and exclude the right. The full ranges begin at zero and end at 3584 for `conic`, 1816 for `directions`, and 630 each for `bands` and `square`.

| Case | First method | Second method | Agreement |
|---|---|---|---|
| Four changes on one side | Quadratic bound on a quotient | Direct linear equations on the average | 269 averages and six partner choices |
| Three choices on one side and two on the other | Bounds on linear combinations | Square tests modulo 593 and 149 | 630 classes, no third filling |
| Three choices on each side | Sections of a conic | Lines through a point | 7,195 classes after the moment test, 2,341 low-weight assignments, no third filling |

The two runs can prune in different orders. The tables `triangles.json.xz` and `repeated.json.xz` are compressed JSON arrays. The file `records.py` defines the column comparisons and checks both lists of classes. The search programs supply the evidence for what happens inside each class.

## Four changes on one side

Suppose two solutions have the same second word. Their first words agree except that four columns consisting of equal signs have been reversed. Each such column switches all nine signs. The files here check the restrictions on this operation.

In a suitable order of the columns the first word has sums +9 at 0 and 1 and −9 at 2 and 4. There are **six** possibilities for the two lists of column sums up to the symmetries of the problem. Independently shifting and reversing the words, applying the same invertible change of step and interchanging words preserve the equations. We can also name either of the two solutions first. No common multiplier is assumed.

In the other direction, take any full sign pair with one of the six pairs of column sums. Flipping those four columns preserves *every individual correlation* of the first word. This follows because the change in the correlation depends only on the shift modulo 37, and summing over the nine shifts with that remainder gives the change in the correlation of column sums. The latter is zero. A failing pair remains a failing pair. No completion of any of these six profiles to a solution is known here.

### Verification of the six classes

In this directory use Python 3.10 or newer with assertions enabled, and a C++17 compiler named `c++`. The scripts use the standard libraries. The temporary executable is removed on exit.

```sh
python3 -B partners.py
python3 -B switch.py
```

The first command enumerates the possible averages of the first two margins using `four.py` and `bounds.cpp`. There are 2,739,031 complete assignments within the rounded quadratic bound. Eighteen integer inequalities leave 269. The command checks the prime proofs and the partner data. The search that discovered the certificates used PARI. Verifying the certificates does not require PARI.

| Test | Count |
|---|---:|
| Average margins | 269 |
| Excluded by a coprime divisor | 157 |
| Excluded at 73 | 2 |
| Requiring choices at split primes | 110 |
| Choices up to reversal | 335 |
| Excluded by the integer autocorrelation bound | 329 |
| Choices realized by a margin | 6 |

Each entry of `margins.json` is a triple consisting of the zero-based index in the lexicographically sorted list of averages, the first margin, and the partner margin. Index 33 has two partners. The twelve pairs before and after switching are inequivalent even at length 37. The program tests the stronger equivalence allowing independent affine permutations of the two margins.

The second command checks six **rejected** pairs of length 333 and the corresponding switched pairs. Entry number i of `signs.json` has the two sign strings for entry number i of `margins.json`. Read positions from zero. Each example has sums one, passes the compressed equations at lengths 1, 3, 9, 37 and passes the eight nonzero shifts divisible by 37. The checker multiplies the signs and independently counts ordered differences between negative positions. It verifies every lag before and after switching.

For your own pair in the displayed normalization, `python3 -B switch.py pair.json` accepts a JSON array of two arrays of 333 integer signs. It requires sums one and the four marked columns. It returns the switched pair, the combined correlation table, and the nonzero shifts that fail. A valid solution must pass all 332.

### Certificate format

The Lucas proofs in `primes.json` are given in dependency order. A row gives p, an element of order p−1, and the full list of prime factors of p−1 with repetitions. Trial division covers the primes below 10,000.

In `witnesses.json` there is one entry per average. An integer records a coprime divisor of the required norm that is not 1 modulo 37. An entry tagged `inert` gives two quadratic factors modulo 73. The other entries are the prime factorization of the norm and one record per choice of prime powers. The functions `places` and `orientations` specify their order. A vector of sum one is an explicit partner. A vector of sum zero tests the proposed divisibility. It would produce an integral word of squared norm four with absolute autocorrelation sum greater than sixteen. This is impossible since the sum of absolute correlations is at most the square of the sum of absolute values, and the latter sum is at most four for such an integer word.

These data classify possible changes conditional on the indicated four columns. They do not exhaust sign pairs without that property.
