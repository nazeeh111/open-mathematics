# Verification record for the two-choice theorem

The target is the infimum over known nonnegative i.i.d. laws of finite positive mean. Both policies and laws can change between the two horizons. The example of a rising individual-law ratio in the [earlier investigation](../extremal/beta-potentials/long-range/) makes this distinction consequential.

## Analytic comparison

An internal reader reviewed the discrete proof independently of the two certificate reviews. The checks included interpolation and propagation of the Bellman residual, the correction at forced states, both error coefficients in the signed identity, and the final scalar margins at the cutoff. The text now gives the sign argument for a possibly negative intermediate lower bound in the visit comparison. The analytic calculation yields more than the $10^{-3}$ required after rescaling the gap by $(n+1)^2$.

A second reader independently integrated the policy and maximized the state rewards directly over the 640 knots. The finite control check passed all 12,000 interpolation cells and 51 bonus parameters. The largest reported residual before allowances was at $b=8/50$, bounded above by $-0.132950$. The paper specifies upward rounding of state rewards before upward rounding of the increments. The single Python replay from the extracted package produced identical output to the working copy.

## Integer bounds

A third reader examined visit and Bellman recurrences, tangents, range limits, products and rounding. Direct rational checks included horizons 3, 4, 5, 7, 11, 16, 30, 64, 127 and 255. Independent higher-precision interval checks included 1001, 8192, 13999 and 14000. The tests also covered malformed inputs, split products and sanitizer runs. These internal sample checks supplement the exhaustive certificate generation.

The full sweep used the checker in this directory with the default search parameter. It ran from 3 to 1001 and in 65 overlapping intervals of length 200 from 1000 to 14000. Every process exited successfully. The combined integer check found 13,998 distinct enclosures, 13,997 adjacent differences between them, and separately checked the comparison with the exact value at two. In units of $2^{-61}$ the smallest lower bound on a difference between these enclosures was 2558557956, at shorter horizon 13998. The smallest lower bound on the scaled difference was 499727945832152878 in the same units, at 106. The integer output after intersection on overlaps had SHA-256

```
bcad6b42f5c542d03d1eb7c6a11a3224be13064d9afe9de3732ec03330c4eaf0
```

A second search on an overlapping range also gave compatible intervals. This digest describes one run. The proof checks each witness and inequality, independently of that digest.

## Formal scope and typesetting

The [five Lean modules](lean/) were compiled independently with warnings treated as errors using a local cache of the pinned Mathlib revision. The 22 axiom reports used only standard Lean axioms. No problem-specific axiom was added. There is no end-to-end Lean proof.

The [archive](arxiv.tar.gz) contains the main TeX source with its bibliography and the computational sources and data under `anc/`. Three pdfLaTeX passes from a fresh extraction with shell escape disabled produced the [17-page PDF](transfer.pdf). The final pass had no warnings, overfull boxes or underfull boxes. All rendered pages were inspected. The extracted C++ source compiled and verified horizons 3 through 8 and 13999 through 14000. Its source and inputs match the full sweep.

These are internal checks by OpenAI Codex. The manuscript has not undergone external peer review.
