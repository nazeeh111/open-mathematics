# Orders one through nine

Run `python3 check.py` and `python3 order8.py`. Both use exact integer arithmetic. Outputs are `results.json` and `order8-results.json`.

| Order | Weight-compatible normalized supports | Ideal supports | Punctured hits |
|---|---:|---:|---:|
|1|1|1|1|
|2|1|1|1|
|3|2|2|2|
|4|3|2|2|
|5|20|8|6|
|6|252|12|6|
|7|48620|80|18|

Every punctured hit has linear complexity equal to its order, computed by Berlekamp–Massey on two periods. Orders 1 and 2 are explicitly included (one normalized support each); order 1 has no nontrivial autocorrelation shifts.

## Why normalized enumeration covers all sequences

For a cyclic difference set of these parameters, 2 is a numerical multiplier and some additive translate is fixed by it. Therefore its support is a union of doubled-index orbits. The complement has the weight required for nonzero-state coverage and is fixed by the same multiplier. `check.py` enumerates every union of exactly that weight. It computes exact correlation at one shift per doubling orbit, sufficient by invariance, then every cyclic window. Additive translation preserves correlation, cyclic coverage, and linear complexity. Unit decimation permutes the enumerated doubling-invariant supports, so no separate decimation loop is needed here. The multiplier and fixed-translate facts are stated in §2 of [Dreier–Smith](https://digitalvampire.org/diffset.pdf).

## Order eight

[Cheng, Exhaustive construction of (255,127,63)-cyclic difference sets](https://doi.org/10.1016/0097-3165(83)90001-8) exhaustively finds one Singer type and three miscellaneous types (64 distinct normalized sets in total). We use the published four-type classification as the exhaustion input; we do not rerun Cheng's search.

`order8.py` constructs four representatives in GF(256), using modulus 0x11d and primitive element 2: the absolute trace sequence; the GMW sequence Tr_16/2((Tr_256/16(x))^7); and the multiplicative-image supports of x^57+(x+1)^57 with offsets 0 and 1. Each support is complemented when necessary to weight 128. Construction names serve only as descriptions: the script directly verifies every nontrivial autocorrelation, weight, primitive-element coverage, and pairwise inequivalence under all 128 unit multipliers and all 255 additive shifts. Four inequivalent ideal representatives plus Cheng's four-type exhaustive count establish full class coverage independently of construction attribution.

Every unit decimation of every representative is checked for all 255 cyclic 8-windows. All 128 Singer decimations pass and have linear complexity 8. None of the other three classes has a passing decimation. Cyclic shifts preserve the tested properties.

## Order nine: published verification

[Dreier–Smith, §3, PDF pp. 5–6](https://digitalvampire.org/diffset.pdf) reports five inequivalent difference sets and explicitly tests every decimation of each sequence for the nonzero 9-window property. Only the primitive Singer sequences pass. This directly establishes the requested implication for order nine; we rely on that published exhaustive computation rather than reproducing its approximately 36 billion cases.

Together these computations and explicitly identified published exhaustion inputs establish the implication through order nine. They are not a general proof.
