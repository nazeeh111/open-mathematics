# Uniform odd-prime filter classification through degree eight

The [degree-nine extension](degree9-filters.md) raises the lower bound on both effective degrees to ten at every odd prime divisor of a smallest outside-family length.

This is a classification of finite **binary-word filter languages**, not a classification of true Golay pairs. For an odd prime p with a root λ²=−1, use ordinary polynomial reversal W* at its own degree, normalize W(0)=1, and ask whether

    A W* = λ B W   in F_p[z]

has a positive finite word with every coefficient of A and B in {−1,+1}. A filter is primitive when gcd(W,W*)=1. Coefficients in the result JSON are in increasing powers of z. Exactly one root, the least positive root, is tabulated; changing root negates B, so this loses no languages. Primes 3 modulo 4 have no such root. The prime 2 is outside this statement.

The complete calculation finds primitive languages only at p=5 or p=13 through degree 8. There are no primitive admitted filters of degrees 1–3. Degrees 4,5,6,7,8 have respectively 8,8,4,4,12 primitive filters at the selected root. All degree 4–7 filters are at p=5. At degree 8, eight are p=5 quartic filters with z replaced by z², and four are the independently certified p=13 length-26 seed filters. Exact coefficient lists, including nonprimitive admitted filters, are in `global_filters.results.json`.

## Completeness argument

For degree d, normalize A(0)=1 and write B(0)=σ. The constant equation forces W_d=σλ. Enumerate all 2^(2d−1) possible coefficient prefixes A_1,…,A_(d−1), B_0,…,B_(d−1). The first d−1 nonconstant equations give a square Gaussian-integer system for W_1,…,W_(d−1), with λ replaced by i. Its unique Gaussian-rational solution follows from the symmetric-Hankel injectivity argument in `prefix-filters.md`. A positive word shorter than d is covered too: concatenating copies multiplies both sides by the same geometric polynomial and produces arbitrarily long positive words with a binary prefix of the required width.

For each distinct Gaussian-rational lift, clear an integer denominator and start at zero history. Explore exactly those transitions on the four full binary letters whose complex coefficient residual is zero. A state stores the last d columns. From every reachable state, also try ending: append d zero columns, stopping at the first nonzero complex residual. Record every nonzero residual of a full-letter attempt and every such first padded residual. This exploration is finite because there are at most 1+4+…+4^d histories; the executable imposes an explicit smaller resource cap and fails rather than certifies if it is reached.

A positive finite exact-complex word is impossible. Indeed A W*=i B W and its complex conjugate (A,B real) imply the polynomial identity W* conjugate(W)+W conjugate(W*)=0, after cancellation of the nonzero A. Write W=(z−1)^k H with H(1)≠0. Reversal gives W*=(−1)^k(z−1)^k H*, where H*(1)=H(1). The coefficient of (z−1)^(2k) in that identity is 2(−1)^k |H(1)|²≠0, a contradiction. Thus a modular accepted word must first depart from the exact-complex transitions, either at a full letter or in its terminal zero padding. Before that departure it has reached one of the explored exact states. Its first nonzero Gaussian-integer residual vanishes modulo the chosen prime ideal, so p divides its ordinary integer norm. Removing common powers of two preserves this test for odd primes. The program factors these norms exactly and tests all p≡1 modulo 4 divisors. There is no guessed upper prime bound.

The preceding reduction requires that the rational lift reduces at p and equals the original prefix's field solution. Therefore **every original prefix**, separately, is solved again over each p≡1 modulo 4 dividing its Gaussian determinant's integer norm. Full affine solution spaces are enumerated by finite-field RREF, including nonzero nullity. This deliberately includes norm-exception primes at which the selected root's system is actually nonsingular; ignoring these could lose filters. Away from the determinant norm, uniqueness and reduction hold, and the integer denominator is invertible. Together the residual and exceptional branches cover every filter admitting a word.

For each candidate, let h=gcd(W,W*) and v=W/h. Since h* = c h for c=±1, cancelling h transforms the equation into A v*=c λ B v. A B-sign flip handles c=−1. The program runs the full finite-state language test on normalized primitive v and verifies every recovered word against the original W equation. At degree zero the first letter cannot satisfy a=λb for binary a,b, so there are no positive words. For positive degree, reachable-history DFA states and d terminal zero-padding checks are exact and have no word-length cutoff. `positive_word` searches for an accepting reachable state; every reachable state other than the zero initial state corresponds to positive length, and a full-letter path cannot return to zero history. Excluded candidate filters therefore have no positive binary word, not merely no short word.

## Reproduction and audit

Run from this directory with Python 3 and no third-party packages:

```sh
python3 -u global_filters.py --degrees 1 2 3 4 5 6 --output global_filters.fast-controls.json
python3 -u global_filters.py --degrees 7 --output global_filters.fast-d7.json
python3 -u global_filters.py --degrees 8 --output global_filters.d8.json
```

Each command defaults to a 180-second budget, reports progress as JSON lines, and exits nonzero with `type=capped` if a resource limit is reached. Increase `--seconds-cap` for a slower machine. Other explicit caps bound exceptional affine assignments, candidate filters, exact-complex states, total new DFA states, and the trial-factor bound. All three cited runs completed without a cap. The degree-eight run took about 144.6 seconds including setup; its 32,768 prefixes gave 16,046 Gaussian lifts, 37,696 original prefix/exception-prime pairs, 516,874 exact-complex states, and 102,668 candidate filters. The maximum residual norm was 209,982,170. It explored 3,225,508 new primitive DFA states, at most 1,435 for one DFA. The initial Fraction-RREF degree-eight attempt reached its time limit. Only the completed Bareiss run contributes the degree-eight result.

|degree|prefixes|Gaussian lifts|field candidates|admitted, including inflations|primitive admitted|
|--:|--:|--:|--:|--:|--:|
|1|2|2|0|0|0|
|2|8|6|4|0|0|
|3|32|18|24|0|0|
|4|128|70|152|8|8|
|5|512|250|928|24|8|
|6|2048|998|4488|68|4|
|7|8192|3962|22272|140|4|
|8|32768|16046|102668|364|12|

The current implementation uses exact Gaussian-integer Bareiss elimination, with exact-division assertions and original-system substitution. Its self-test compares every degree≤4 prefix and selected degree5–8 prefixes with independent Gaussian Fraction-RREF. Full candidate hashes, admitted lists and determinant-norm histograms for degrees1–7 agree with the independent Fraction-RREF implementation's complete runs. The fixed-F13 enumeration `p13_filters.results.json` independently agrees at every degree1–8. The degree-five primitive filters equal the published length10 seed quotient orbit; the degree-eight p5 filters equal quartic dilation. Dependencies are `low_degree.py` (exact Gaussian arithmetic and DFA construction) and `prefix_filters.py` (reference Gaussian solver/self-tests), using only Python standard library thereafter.

`global_filters.results.json` merges three completed runs and pins their executable and dependency SHA-256 hashes; this is not presented as one continuous run. Executable SHA-256: `bbe967e28ecc0d0e477afa76dfd63384f8047f1c6b69d0370451318aed26cf67`.

## Scope of the positive languages

The degree-five filters have length10 witnesses. Degree-seven filters have length20 Golay witnesses, including the known primitive20 seed. Degree-six primitive filters have length20 witnesses which **fail** true autocorrelation (lag10 sum −10); even a shortest mirror-compatible length40 witness still fails (lag10 sum −20). Thus degree-six language acceptance is not evidence of a new Golay seed, and these counts alone do not establish descent or exclusion for its true Golay subset. Degree-eight p13 languages have the separate exact four-block/26-column Gram certificate in `p13_filters.md`. No assertion here classifies all Golay lengths or proves the unrestricted objective, and no priority claim is made.

[Exact integer sign analysis](p5-filter-study.md) excludes every degree-six language at prime five at every Golay length, by its common nonconstant Laurent norm factor. The [companion paper](filter-descent.pdf) combines the modular languages with block descent.

[Archived individual runs and reference implementation](certificates/filter-degree8-controls.tar.gz) include the three inputs to the merged report and the independent Fraction-RREF controls.
