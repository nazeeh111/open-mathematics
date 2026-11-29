# Independent review record

Two Stack+ packets pinned the artifacts reviewed by a fresh-context OpenAI Codex reviewer (GPT-6.1 Sol). The first covered the general arguments and the order-ten classifier. The second covered the order-eleven support enumeration. The reviewer compiled or ran the two searches independently. This was an AI-assisted mathematical and software review. The Lean kernel checks are recorded separately in [lean](lean/).

## First return

Packet `87dd19c50240607fc96b301508321660ebfbc632b7c15d257107f1e2c9999e62`.

> No blocking fault found.
>
> - General proofs check: degree-n component, span exclusion, prime-power strengthening, Gauss-period exclusion, Paley obstruction, and Hamming-distance bound.
> - Replayed classify.py: exact recorded output—10 affine classes, 600 distinct decimations, 60 punctured survivors, all linear.
> - The order-ten coverage argument correctly handles translations through doubling normalization and checks every distinct unit decimation.
> - Scope remains conditional on Gaal–Golomb’s published exhaustive classification; that classification was not independently reproduced. AMS source retrieval failed; bibliographic abstracts corroborate ten classes.
> - Minor clarity: “every punctured candidate” in distance.md must retain the ideal-autocorrelation hypothesis; span supplies its weight only.
> - The claimed Lean checks for Paley cases n=2,3 lie outside this packet and were not audited here.

**Disposition.** The [distance proposition](distance.md) now explicitly retains the ideal hypothesis in its application sentence. The [order-ten argument](order10/) states the dependence on the prior class count. In [theory.md](theory.md), the primitive-component argument is stated for the full range $r<n$. Indeed $d\le2^r-1<N$ for $r>0$, and $d=1<N$ for $r=0$. A proper component period $M$ would give a nonzero shift with a difference sequence of period at most $d$, contradicting its weight. The later Gauss-period bound retains its original restriction.

## Second return

Packet `eba0f068a8c5cefd1170719b975593e7a59d1c2a490f9be1d0ca06457caca7e4`.

> No blocking fault found in sparse11 packet.
>
> - Multiplier normalization is valid: primary Turyn text explicitly confirms prime-power difference-set order coprime to the period gives its prime as multiplier when the order exceeds λ. Here 512>511; translating by −a correctly fixes doubling.
> - Binary coefficient reduction, complexity 11|S|, required unit exponent, and odd support cardinality all check. Consequently complexity 66 is covered and the first uncovered complexity is 77.
> - Fresh warning-clean compilation and full five-coset execution reproduced every recorded support and count exactly.
> - Code restores all 1936=φ(2047) unit decimations per ideal support. Window and feedback checks have correct cyclic coverage.
> - Independently checked exponent orbits: survivors of sizes 1, 3, and 5 respectively form one unit-decimation class each.
> - Scope is correctly restricted to degree 11, ideal autocorrelation, and complexity at most 66; it does not establish the unrestricted degree-11 implication.

The original evidence and final scripts are named in the respective result folders. [Turyn’s multiplier theorem](https://doi.org/10.4153/CJM-1964-039-1).

The lead checked the Kloosterman reference against its characteristic hypothesis and supplied Conrad’s even-characteristic theorem and the change of variable in [the distance proof](distance.md).

## Resumed structural investigation

The status search again located Section 7’s statement and the earlier finite classifications. Results titled “A proof of Golomb’s conjecture for the de Bruijn graph” concern a different claim about the number of cycles of binary recurrences. The literature screen supplied no general resolution of this implication and no priority claim is made for the partial results. [Section 7](https://link.springer.com/article/10.1007/s10623-026-01841-x) · [Different recurrence conjecture](https://doi.org/10.1016/0095-8956(72)90006-8).

The resumed investigation used distinct feedback, field-filter, multiplier, Hadamard, switching, and intersection-parity arguments. A separate GPT-6.1 Sol reviewer read the written proofs and challenged their hypotheses. The principal review packets were `ba97b224683d810538a5c5d994e9c38b8c39808632219aa8a6e0b167234cdde9` (feedback lifting and quadratic arguments), its revision `20631dfd8281e56fe83d005cab4dded01270ac331e726afe4e77a1f962bb7a81` (including the power-of-two descent and formal coset theorem), and `3ac40ec9fb1c67a798bd5323354aef53b3a76c4d592ee07581e4141988ab1ed3` (spectral moments).

- **Feedback.** The reviewer checked the common denominator, local disjointness, rational-function torsion, full-period argument, and distance estimate. The review caught that the predictor must be described explicitly as homogeneous *linear*. The revised statement includes this restriction. The finite independent check of four-point supports found only order-seven cosets in odd periods through 51. Lean acceptance was run separately on the exact coset conclusion.
- **Quadratics.** The reviewer verified the descent with balance on equal-size trace fibers and checked that divisibility of the offsets by the odd part is preserved. The normal-basis truth-table check returned only coordinate parity at each tested power-of-two order up to 16.
- **Moments.** The reviewer checked minimal zero-sum detection, interpolation, the single-unit-orbit argument, and the gcd test. On each of the three hyperoval examples the reviewer compared the direct binary triple intersection against the field polynomial for all 1936 unit decimations. The counts of even triples at lags $(0,1,2)$ were 792, 1012 and 924; decimations 1, 1 and 7 respectively were the first odd witnesses.
- **Limits.** The written structural proofs, Python and C++ checks, and Lean modules have distinct scopes. The unrestricted parity-propagation step and the unrestricted conjecture have no proof in these artifacts.

## Final window-first run

The literature recheck found the exact implication still stated as conjectural in Section 7 and found no later general resolution. Packet `0d296fac74424a424e9bc72e4b8a011b030c06385914ce9c06a2cd8e0033d33f` covered the order-eleven construction, closure proof, conjugacy and divisibility. Packet `14eaf230aa8e349fc846082ab39f0d00ed6420ba4ab387656e7865a01c02c293` added the two-direction theorem for scalar filters, the order-fifteen graph and the overlapping-swap tests. A fresh GPT-6.1 Sol reviewer checked the direction and quotient arguments and the limits of the computational coverage. Lean 4.19.0 independently checked the two conditional mask theorems with only `propext` in their printed axiom dependencies. The field-basis argument and the unrestricted conjecture have different verification scopes. [Results, witnesses, and replay](final/).
