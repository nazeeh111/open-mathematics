# Signs at opposite positions

Choose a center independently in each circle of 333 signs. There are 166 unordered pairs at equal nonzero distances from each center. In each word choose a rule, either “equal” or “opposite”. **At least five of the 332 comparisons must break their rule** in any solution. This holds for all choices of centers and both rules independently. No multiplier is assumed.

Every solution is **at least six sign changes** from any pair of normalized words in which each word is either symmetric or skew about its own center. Each failed comparison takes a separate change to fix. Keeping each sum equal to one forces the number of changes to be even.

The existence problem stays open. If a skew or symmetric word is part of a solution, the other word has at least five agreements and at least five disagreements about *every* center.

## Run the verification

Use a standard Python 3.11 or later with assertions enabled. The last command needs a C++17 compiler. Run from this directory.

```sh
python3 -B verify.py --limit 4
python3 -B unequal.py --limit 4
python3 -B mixed.py --limit 4
python3 -B run_rows.py
```

Use `--limit 3` with any of the first three commands for a smaller test. The full bound for disagreements uses both `unequal.py --limit 4` and `run_rows.py`. A local cache for the first command is optional. Append `--cache ../cache` to keep completed blocks after an interruption. Use an empty directory for an independent run. Only reuse files produced by your own checker. The checker rechecks the full orbit count and prime certificates before using any cached results.

## Counting agreements

For a centered word, put half the sum of each opposite pair in both its positions, keeping the central sign. This is the even part. Its entries away from the center are zero or signed agreements. Add entries in each residue class modulo 37. In a nonzero column and its opposite, the two sums agree. A positive label in the data contributes +1 at both positions. A negative label contributes −1 at both positions. Repetitions are allowed. The sum in column zero is forced by the total one.

The cost of one list is half the sum of the absolute values of these 37 entries, after subtracting one from that sum. It can only decrease under projection. `check_axes.py` expands each representative by exchanging the two words and multiplying their column labels by every unit up to sign. It counts the full set before the reductions by distributing positive and negative multiplicities over disjoint supports. Each orbit has to be new. Their cardinalities must sum to that full count.

| Joint cost | Labeled possibilities | Orbits | Divisor | Inert prime | Gaussian residues | Short multiples |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | — | — | — | — |
| 1 | 36 | 1 | 1 | 0 | 0 | 0 |
| 2 | 972 | 28 | 18 | 0 | 5 | 5 |
| 3 | 17,514 | 487 | 335 | 0 | 94 | 58 |
| 4 | 263,250 | 7,335 | 5,016 | 5 | 1,603 | 711 |

The zero case requires separate work because opposite agreements can cancel in a column. The checks in `central.py` cover this case through four agreements. They test the row energies and the placement of all three remaining mixed patterns. The nonzero cases use real cyclotomic norms, Gaussian integers, divisibility and the trace bounds. The last column uses 1,061 short vectors for 1,053 Gaussian norm choices. In six choices, a prime can divide the unknown at more than one place. The checker splits these into all allowed cases, including choices in a quadratic residue field. The least positive gap is 19,656.

## Counting disagreements

The other half of a sign word is obtained by subtracting the reflected word and dividing by two. At each unequal pair it gives +1 at one site and −1 at the other. In the projection a positive label adds one at the labeled site and subtracts one at its opposite. A negative label reverses the two signs. After cancellation the number of labels can only decrease. The checker accounts for the two independent reflections, common changes of column scale and interchange.

| Joint cost | Labeled possibilities | Orbits | Divisor | Inert prime | Gaussian residues | Short multiples |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 72 | 1 | 0 | 0 | 0 | 1 |
| 2 | 2,592 | 28 | 22 | 1 | 4 | 1 |
| 3 | 62,232 | 541 | 388 | 1 | 99 | 53 |
| 4 | 1,121,472 | 8,784 | 6,128 | 4 | 1,809 | 843 |

At positive cost the checker verifies 9,354 orbits. There are 1,188 Gaussian norm choices requiring vectors. Subdividing 15 choices at individual primes gives 1,231 vector tests. The least positive gap is 39,668.

### When both columns are symmetric

Suppose both lists of 37 column sums agree with their reversals about the chosen centers. Each difference within a word contributes to its odd part. In this case all contributions cancel after summing into columns. **Even then at least five pairs must be unequal.** This treats zero projected cost only. Neither sign word is assumed to have a multiplier.

To see what remains after cancellation, keep three rows in each column. Each cell is the sum of three signs at indices spaced 111 apart, so it is one of −3, −1, 1, 3. Its odd part is half the difference from the reflected cell. In a noncentral pair of columns we can record the odd part by just one triple with sum zero. Such a nonzero triple costs at least two unequal pairs. Hence at most two triples need to be placed across the two arrays when testing a bound of four. In column zero record the signed difference in its two noncentral cells.

The row energies, a nine-row test and the norm at order 111 leave twelve cases. For the noncentral part of the calculation, `central4.py` recovers all 42 profiles. It verifies 25 coprime divisors and three rank exclusions and checks the two previous Gaussian exclusions using the smaller file. The disjoint cases supported in column zero use the power and row tests in `unequal.py`.

For each surviving profile, `ternary.cpp` and `contrast.cpp` use two representations of the three rows and two different implementations of elimination over the integers modulo three. Both programs examine all $3^{18}=387{,}420{,}489$ assignments of the initial digits per profile. They reconstruct possible three-row arrays and test the required correlations. Across all twelve profiles the counts agree in every block. None passes.

Use a C++17 compiler for this test. Each program takes 729 blocks, numbered 0 to 728. The command below checks the first block and saves a restart file. Removing the range options then checks the other blocks. Use separate cache directories for concurrent processes.

```sh
python3 -B run_rows.py --cache ../rows-cache --start 0 --stop 1
python3 -B run_rows.py --cache ../rows-cache
```

A run restricted to one block or one program checks only that part. The six totals after each identifier are the initial assignments, linear systems, solutions, reconstructed arrays, arrays with the required row sums, and arrays also passing the lag tests. The data in `counts.json.xz` give comparison counts, so a standalone proof requires running the enumeration.

## Combining the two tests

Count agreements in the first word and disagreements in the second. Exchanging the words covers the other order. Add the projected even part of the first word to the projected odd part of the second to make a row X. The two unused parts give a row Y. The two new rows have the same parity at each site. Their combined autocorrelation still equals 650 at zero and −18 elsewhere.

| Joint cost | Labeled possibilities | Orbits | Divisor | Fixed prime | Short multiples |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 0 | 0 |
| 1 | 54 | 2 | 2 | 0 | 0 |
| 2 | 1,620 | 54 | 43 | 1 | 10 |
| 3 | 34,041 | 1,028 | 749 | 12 | 267 |
| 4 | 552,339 | 16,083 | 11,963 | 144 | 3,976 |

Each class in the last column can have several ways to distribute prime factors between Y and its reversal. The checker covers all 28,206 distributions using 28,130 vectors. A vector can work for more than one distribution. The least positive gap is 8,968.

## Files

* `columns-4.json.xz` is a compressed JSON object. Each column record lists two signed supports and a certificate. A zero denotes the central case. A positive integer specifies a coprime divisor congruent to 3 modulo 4. Other records specify a factorization and all required residue classes with a short multiple for each, or a rank obstruction. For a subdivided case the file also supplies the prime, its residue field data, and a vector for each choice.
* `unequal.py` checks `unequal-4.json.xz` using 12,153 Lucas and 2,985 elliptic primality certificates. The smaller file `unequal.json.xz` also provides the earlier order-111 prime proofs for `central4.py`.
* `mixed.py` checks `mixed-4.json.xz` using 18,260 Lucas and 4,606 elliptic primality certificates. It tests every allocation directly, without an ideal character test.
* `ec_proofs.py` checks the prime certificates for all three files. The larger agreement file has 13,248 prime certificates. The elliptic proofs are PARI Atkin–Morain chains. Every chain ends at a separately proved prime. Nothing requires a number field package or an elliptic curve package to verify.
* `verify.py` checks the agreement bound. Finding the short vectors used lattice reduction. Checking their stated divisibility and inequalities uses only integers.

The bounds concern pairs of opposite positions in each word. The [eight-disagreement result](../../eight/) compares the two words with each other.
