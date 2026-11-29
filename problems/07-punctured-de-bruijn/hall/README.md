# Exact finite Hall-family check

Run `python3 check.py`; output is `results.json`. All predicates use integer arithmetic. Twelve presentations per period cover both primitive-generator orientations modulo 6 and all six multiplicative decimation classes. Duplicated class sets are deliberately retained. Every unit modulo the prime period has one such class. Additive shifts are immaterial to periodic correlation, cyclic window coverage, and linear complexity. Complementing the Hall support gives the required weight (p+1)/2; the uncomplemented support cannot be a punctured binary de Bruijn cycle.

Autocorrelation is computed exactly by big-integer XOR/popcount at one shift in each of six multiplicative classes. This is exhaustive because each support is invariant under multiplication by the sixth-power subgroup. Windows are checked at every cyclic position. On simultaneous ideal/window hits, Berlekamp–Massey over two periods computes linear complexity; complexity n certifies an n-stage LFSR (together with the already checked full nonzero-state coverage).

## Exhaustion of periods

Hall's condition p=4u²+27 and p=2^n−1 gives u²+7=2^(n−2). The Ramanujan–Nagell theorem has positive solutions (u,n−2)=(1,3),(3,4),(5,5),(11,7),(181,15). Thus candidate periods are 31,63,127,511,131071; discarding composite 63 and 511 leaves exactly the three tested prime periods. This establishes exhaustion only of the prime-period Hall sextic construction, not arbitrary ideal sequences.

Sources: [Harcos, A 2-adic approach to the Ramanujan–Nagell equation](https://users.renyi.hu/~gharcos/ramanujan_nagell.pdf) gives a proof and the complete solution list. [Difference Sets from Unions of Cyclotomic Classes, Theorem 2.8](https://philjournalsci.dost.gov.ph/images/pdf/pjs_pdf/vol150no6B/difference_sets_from_unions_of_cyclotomic_classes_.pdf) records Hall's construction C0 ∪ C1 ∪ C3. Generator choice matters; direct correlation filtering avoids assuming every primitive root gives the Hall difference set.

## Verified result

Each prime has six ideal presentations among twelve (some duplicate supports). At p=31 all six pass the nonzero 5-window predicate and have linear complexity 5, hence are m-sequences. At p=127 none passes: ideal presentations have 83, 88, or 90 distinct 7-windows instead of 127. At p=131071 none passes: ideal presentations have 82804, 82966, or 83088 distinct 17-windows instead of 131071. Thus no non-m-sequence counterexample occurs anywhere in this finite Hall family, including all unit decimations and cyclic shifts.
