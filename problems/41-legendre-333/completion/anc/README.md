# Changing four entire columns

This is a restricted result for length 333. The existence question is open.

A column consists of the nine positions with a prescribed remainder modulo 37. Suppose two solutions have the same second word. Their first words agree except that four columns consisting of equal signs have been reversed. Each such column switches all nine signs. The files here check the restrictions on this operation.

In a suitable order of the columns the first word has sums +9 at 0 and 1 and −9 at 2 and 4. There are **six** possibilities for the two lists of column sums up to the symmetries of the problem. Independently shifting and reversing the words, applying the same invertible change of step and interchanging words preserve the equations. We can also name either of the two solutions first. No common multiplier is assumed.

In the other direction, take any full sign pair with one of the six pairs of column sums. Flipping those four columns preserves *every individual correlation* of the first word. This follows because the change in the correlation depends only on the shift modulo 37, and summing over the nine shifts with that remainder gives the change in the correlation of column sums. The latter is zero. A failing pair remains a failing pair. No completion of any of these six profiles to a solution is known here.

## Reproduction

In this directory use Python 3.10 or newer with assertions enabled, and a C++17 compiler named `c++`. The scripts use the standard libraries. The one temporary executable is removed on exit.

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

## Certificate format

The Lucas proofs in `primes.json` are given in dependency order. A row gives p, an element of order p−1, and the full list of prime factors of p−1 with repetitions. Trial division covers the primes below 10,000.

In `witnesses.json` there is one entry per average. An integer records a coprime divisor of the required norm that is not 1 modulo 37. An entry tagged `inert` gives two quadratic factors modulo 73. The other entries are the prime factorization of the norm and one record per choice of prime powers. The functions `places` and `orientations` specify their order. A vector of sum one is an explicit partner. A vector of sum zero tests the proposed divisibility. It would produce an integral word of squared norm four with absolute autocorrelation sum greater than sixteen. This is impossible since the sum of absolute correlations is at most the square of the sum of absolute values, and the latter sum is at most four for such an integer word.

These data classify possible changes conditional on the indicated four columns. They do not exhaust sign pairs without that property.
