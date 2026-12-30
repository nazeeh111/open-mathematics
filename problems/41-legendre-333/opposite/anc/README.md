# Signs at opposite positions

Choose a center independently in each circle of 333 signs. There are 166 unordered pairs at equal nonzero distances from each center. Count one when the two signs in a pair agree, and add the two counts. The calculations through cost three give **at least four agreements and at least four disagreements in these 332 comparisons** in any solution. It allows every choice of centers. No multiplier is assumed.

The existence problem stays open. A skew circle has zero such agreements about its skew center. If it is part of a solution, the other circle must supply the whole minimum about *every* center.

## Run the verification

Use a standard Python 3.11 or later with assertions enabled. Run from this directory.

```sh
python3 -B verify.py --limit 3
python3 -B unequal.py
```

A local cache for the first command is optional. Append `--cache ../cache` to keep completed blocks after an interruption. Use an empty directory for an independent run. Only reuse files produced by your own checker. The checker rechecks the full orbit count and prime certificates before using any cached results.

## Counting agreements

For a centered word, put half the sum of each opposite pair in both its positions, keeping the central sign. This is the even part. Its entries away from the center are zero or signed agreements. Add entries in each residue class modulo 37. In a nonzero column and its opposite, the two sums agree. A positive label in the data contributes +1 at both positions. A negative label contributes −1 at both positions. Repetitions are allowed. The sum in column zero is forced by the total one.

The cost of one list is half the sum of the absolute values of these 37 entries, after subtracting one from that sum. It can only decrease under projection. `check_axes.py` expands each representative by exchanging the two words and multiplying their column labels by every unit up to sign. It counts the full set before the reductions by distributing positive and negative multiplicities over disjoint supports. Each orbit has to be new. Their cardinalities must sum to that full count.

| Joint cost | Labeled possibilities | Orbits | Divisor | Gaussian residues | Short multiples |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | — | — | — |
| 1 | 36 | 1 | 1 | 0 | 0 |
| 2 | 972 | 28 | 18 | 5 | 5 |
| 3 | 17,514 | 487 | 335 | 94 | 58 |

The zero case requires separate work because opposite agreements can cancel in a column. The checks in `central.py` cover this case even through four agreements. They test the row energies and the placement of all three remaining mixed patterns. The nonzero cases use real cyclotomic norms, Gaussian integers, divisibility and the trace bounds. The last column uses 76 short vectors, with least positive gap 48,546 under the separate parity calculation.

## Counting disagreements

The other half of a sign word is obtained by subtracting the reflected word and dividing by two. At each unequal pair it gives +1 at one site and −1 at the other. In the projection a positive label adds one at the labeled site and subtracts one at its opposite. A negative label reverses the two signs. After cancellation the number of labels can only decrease. The checker accounts for the two independent reflections, common changes of column scale and interchange.

| Joint cost | Labeled possibilities | Orbits | Divisor | Inert prime | Gaussian residues | Short multiples |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 72 | 1 | 0 | 0 | 0 | 1 |
| 2 | 2,592 | 28 | 22 | 1 | 4 | 1 |
| 3 | 62,232 | 541 | 388 | 1 | 99 | 53 |

At cost zero a symmetry of the 37 column sums and the energy in the three row sums restrict the possible profiles. The checker handles them with a nine-row calculation and three mixed norms. At positive cost, 71 short multiples are needed. The least positive gap is 103,839.

## Files

* `columns-3.json.xz` is a compressed JSON object. Each column record lists two signed supports and a certificate. A zero denotes the central case. A positive integer specifies a coprime divisor congruent to 3 modulo 4. Other records specify a factorization and all required residue classes with a short multiple for each, or a rank obstruction.
* `unequal.py` checks `unequal.json.xz` using 647 Lucas and 165 elliptic primality certificates.
* `ec_proofs.py` checks these and the 717 Lucas and 166 elliptic primality certificates in the first file. The elliptic proofs are PARI Atkin–Morain chains. Every chain ends at a separately proved prime. Nothing requires a number field package or an elliptic curve package to verify.
* `verify.py` combines the checks. Finding the short vectors used lattice reduction. Checking their stated divisibility and inequalities uses only integers.

The bounds concern pairs of opposite positions in each word. The [eight-disagreement result](../../eight/) compares the two words with each other.
