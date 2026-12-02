# Binary aperiodic Golay pairs at length 136

**No binary aperiodic Golay complementary pair exists at length 136.** The search covered 124 reciprocal factor shapes and 118,980,138,471 raw assignments, with 69,524,783,104 primitive assignments. Descent and polynomial tests left 19,803 ordered selector pairs. Reversing the second row preserves its autocorrelations and swaps the selectors, leaving 18,854 unordered pairs to test. Sign parity rejects 18,496, and the modulo-eight equations reject 358. Both replay paths produced the identical sign table. The Lean 4 kernel checked every archived sign exclusion in both orders. Lean also verifies the descent flag for either selector and the two nonconstant central masks. The exhaustive factor enumeration and the comparison of the published numerical table with the generated theorem inputs use external arithmetic. [Lean scope and reproduction](../lean/length136-verification.md) · [Kernel receipt](../certificates/136-kernel-receipt.json)

[Derivation and full enumeration](fixed-factor.md) · [Independent implementation checks](review.md) · [Detailed totals](../certificates/136-replay.json) · [Sign table](../certificates/136-signs.tsv) · [Shard coverage audit](../certificates/136-shard-review.json)

To check both compressed transcripts, use Python 3.10 or later from this directory. The verifier checks ranges and reconstructs masks and signs. A fresh exhaustive reproduction also runs the C++ enumerators described below and in the linked derivation.

~~~sh
mkdir -p .run
python3 verify_archive.py ../certificates/136-degree56.log.gz ../certificates/136-high.log.gz .run/signs.tsv
cmp .run/signs.tsv ../certificates/136-signs.tsv
~~~

## Degrees through 56

A normalized primitive selector at length 136 with denominator degree at most 56 cannot come from a Golay pair. The [factorization](../even-factors.md) and [primitive reduction](../primitive-selectors.md) justify enumerating these denominators. For each fixed selector the solver enumerates every possible binary parity partition. Regular and period-eight selectors descend to the excluded length 68. The remaining partitions face sign constraints from the ordinary aperiodic lags.

| Quantity | Count |
| --- | ---: |
| Factor shapes | 84 |
| Raw short assignments | 868,537,831 |
| Nonprimitive assignments | 423,941,607 |
| First-selector descents | 6 |
| Infeasible partitions (assignments) | 348,100,090 |
| Feasible assignments | 96,496,128 |
| Partitions across feasible assignments | 96,652,403 |
| Second-selector descents | 96,634,800 |
| Rejected by sign parity | 17,182 |
| Rejected modulo eight | 421 |

To regenerate the complete degree-56 transcript, run from this directory with a C++17 compiler and Python 3. The auditor checks uninterrupted ranges for each factor, compares primitive counts with an independent formula, validates each emitted pair by ordinary polynomial multiplication and performs the sign tests.

~~~sh
c++ -O3 -std=c++17 short_factors.cpp -o short_factors.local
./short_factors.local 0 56 --emit > degree56.local.log
python3 audit_short.py 56 degree56.local.log
~~~

To replay only the sign and coverage audit, decompress the [archived transcript](../certificates/136-degree56.log.gz) and pass its pathname to the same auditor. The [receipt](../certificates/136-degree56.json) records the totals and source and artifact digests. The [eightfold reduction](../eightfold.md) and independent degree-split counts leave 69,080,186,880 distinct primitive selectors outside this calculation. The high-degree calculation covers the remaining search domain.
