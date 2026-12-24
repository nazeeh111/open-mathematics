# Sign triples in Legendre pairs of length 9m

The proof in `paper.tex` is independent of computations. The script
checks the parameter examples and the sign data in the last section.
Run `python3 -B check.py` here with Python 3.10 or later, using the
standard library and keeping assertions enabled.

- For each of 45 and 117 the script checks the sums, computes every
  correlation by signed products and counts differences of negative
  supports independently. It checks all relative translations in both
  orientations. At 117 the two hexadecimal integers encode the
  positive supports in the first example in Kotsireas and Koutschan,
  [section 4.1.1, case (I)](https://arxiv.org/pdf/2101.03116v3#page=13).
  The least significant bit is position zero.
- The changed pair at 45 preserves the sums, lag 15 and the primitive
  Fourier equations. Its second word changes by a word of period 15.
  Its combined lag one equals 6.
- At 333 the script builds the two examples directly from the labels
  and compares their compressions at every proper divisor. Their
  length-nine projections have combined correlation 594 at zero
  and −74 elsewhere. They have the right lag 111 but both fail at lag
  one. No correctness claim is made about the 37 or 111 equations.
- The alignment test compares direct constancy on triples to equality
  of the two integer coefficients in the Eisenstein basis. The minimum
  over all relative translations and both orientations is 3 and 8 for
  the Legendre pairs at 45 and 117. It is 0 and 2 for the two
  nonexamples at length 333.

No length-333 Legendre pair is asserted.
