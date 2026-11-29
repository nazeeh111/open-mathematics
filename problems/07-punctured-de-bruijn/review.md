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
