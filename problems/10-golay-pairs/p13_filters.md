# Exhaustive low-degree reciprocal filters over F13

**Checked finite classification.** Normalize `W0=1` and let
`A W*=lambda B W` for two nonempty binary rows and a root of minus one
over `F_13`. Among filters of degrees one through eight, positive finite
words occur only at degree eight. There are exactly four such filters
at either root. They are the published length-26 seed filter, its
reciprocal, and their common alternating substitutions. Every accepted
language is exactly its four-word, length-26 block code. No other
positive-word language occurs in this degree range.

This is an all-length language classification for a bounded filter
degree, not a finite search over row lengths. It does not classify
higher-degree filters or settle the Golay length conjecture.

## Exhaustive fixed-field prefix systems

The program uses only arithmetic modulo 13. No Gaussian lifts or
prime bounds are enumerated. Normalize `A0=1,B0=sigma` and
`Wd=sigma*lambda`. For each of the `2^(2d-1)` sign prefixes through
index `d-1`, solve the first `d-1` nonconstant coefficient equations
for `W1,...,W_(d-1)`:

`sum(t=1..d-1) (A_(j-d+t)-lambda B_(j-t))*Wt
 = lambda*(B_j-sigma A_j)`, for `j=1,...,d-1`.

Out-of-range coefficients are zero. Every actual finite binary word
has length divisible by 13: the filter relation implies its two-row
norm vanishes modulo 13, including the central coefficient `2n`.
Thus every positive word has at least 13 columns, so all prefix signs
used through degree eight are present.

Every affine solution is enumerated, including singular systems.
The source cross-checks every singular system's rank and consistency
with an independent opposite-pivot elimination, and verifies all
emitted solutions in the original coefficient equations. Small systems
are independently compared with brute-force enumeration.

It suffices to use root five. Changing to root eight is exactly
`B -> -B`, which bijects prefixes and accepted words while leaving
`W` fixed. This equality is also tested on the small systems and both
roots are explicitly checked for the admitted seed languages.

| Degree | Prefixes | Consistent | Inconsistent | Raw prefix solutions | Unique filters | Positive-word filters |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 2 | 0 | 2 | 2 | 0 |
| 2 | 8 | 8 | 0 | 8 | 6 | 0 |
| 3 | 32 | 32 | 0 | 32 | 18 | 0 |
| 4 | 128 | 128 | 0 | 128 | 70 | 0 |
| 5 | 512 | 464 | 48 | 464 | 218 | 0 |
| 6 | 2048 | 1952 | 96 | 1952 | 958 | 0 |
| 7 | 8192 | 7764 | 428 | 8580 | 4126 | 0 |
| 8 | 32768 | 30728 | 2040 | 32360 | 15798 | 4 |

At degree seven there are 68 consistent nullity-one systems; at degree
eight there are 136. Each contributes all 13 solutions. Every other
consistent system has nullity zero. All inconsistent singular systems
have nullity one. Binomial candidates are retained in these counts and
the DFA excludes them; no analytic prefilter silently changes the totals.
Degree zero is impossible directly from the constant coefficient equation.

## Complete finite languages

For each candidate the exact coefficient-recurrence DFA remembers the
last `d` binary column pairs, begins with zero padding and permits
zero padding only after the end. Acceptance tests all final polynomial
coefficients. Exhaustive reachable-state closure therefore checks every
finite word, without a row-length cutoff. The complete audit visited
680,676 DFA states in total; the largest single graph had 511 states.

The four admitted coefficient vectors, in ascending order, are

```
(1,3,5,4,5,10,12,2,5)
(1,3,5,2,1,6,1,11,8)
(1,10,5,9,5,3,12,11,5)
(1,10,5,11,1,7,1,2,8).
```

The second is the ordinary reciprocal of the first normalized to
constant one; the other two replace `z` by `-z`. Every shortest positive
word has length 26.

For each filter and each root, the verifier constructs the four accepted
26-column blocks. A totalized product automaton compares the full
recurrence language with arbitrary concatenations of those blocks.
All 312 reachable product states agree in acceptance. Hence these are
**exact** block-code descriptions, not just examples of admitted words.

Taking half-sums and half-differences of two independent signed blocks
produces two integer polynomial columns `u,v`. Every coefficient of the
Laurent identities is checked at lags `-25,...,25`:

`u^dagger u=v^dagger v=26`, `u^dagger v=0`.

Thus a word of length `26m` decodes into binary outer rows `E,F` and
has norm `26*(EE^dagger+FF^dagger)(z^26)`. True Golay complementarity
is therefore equivalent to complementarity of the outer pair. In
particular a degree-eight gcd or quotient at prime 13 forces a descent
to a binary Golay length divided by 26. This statement does not assert
that the full gcd remains degree eight in every converse construction.

## Published controls and scope

The source uses the published length-26 seed
`P P P Q -P P P -Q -P P -P Q Q*` and checks every ordinary correlation.
For its common factor the recurrence rows are `A=Y,B=X*`, at root five.
The reciprocal filter uses `A'=B,B'=-A`; common alternating substitution
covers the other two filters. Negating the second row handles root eight.
These transformations preserve binary complementarity. The four
finite-language and Laurent-Gram certificates are checked at both roots.

Run:

```sh
python3 p13_filters.py --max-degree 8 --output p13_filters.results.json
```

The checked run completed in about 16 seconds. At degree eight, prefix
construction took 4.28 seconds and all DFA checks 8.78 seconds on the
shared host. Defaults explicitly cap an individual affine space at
100,000 solutions, the unique filter count at 200,000, aggregate DFA
states at five million and elapsed work at 120 seconds. No cap was hit;
a cap would stop with an incomplete report rather than an exclusion.
The JSON preserves all counts, nullity histograms, canonical candidate
hashes, admitted words, language certificates and the source digest.

[Exact source](p13_filters.py) · [Run report](p13_filters.results.json) ·
[Detailed output](p13_filters.results.jsonl)

Lean verifies the modular-equation-to-block implication and inverse length descent for all eight listed degree-eight filter/root cases. The finite-field prefix search establishing completeness of the filter list remains outside Lean. [Kernel scope and replay](lean/filter-verification.md).
No priority claim is made, and no raw fold job was launched.
