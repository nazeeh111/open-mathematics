# Verification of the three-choice comparison

## Result and model

[Theorem 1.1](three.pdf) compares the infima of the two optimized ratios at all adjacent horizons with three available selections. The observations have a common known law on the nonnegative real line, independent across time, with finite positive mean. The policy sees only the observed prefix and may have independent private randomness. The benchmark is the expected sum of the three largest observations. The law varies in each infimum. This quantifier order matters for the tests below.

The [application](anc/Check.lean) states the comparison in the product probability space in terms of measurable selection events. [TrioComplete](../monotonicity/lean/Prophet58/TrioComplete.lean) proves strict decrease, the lower bound $1/(100T(T-2))$, the improvement to $1/(8T(T-2))$ through $T=214$, an upper bound on the first drop, convergence and the strict correction above the infimum. The [general comparison](../monotonicity/monotonicity.pdf) has its own [verification record](../monotonicity/review.md).

## Independent readings

Two Codex reviewers read a fixed packet in separate fresh contexts. The mathematical reader reconstructed the finite comparisons, the stopped-moment estimate, the deletion argument, the beta payment and the interpolation proof. The formal reader examined the quantifiers, the use of the product experiment and the interface between data, declarations and theorems. Both checked all 212 reciprocal comparisons. Neither found an error affecting the statement. These were internal AI reviews. Neither reader relied on a successful build to infer the mathematics. The compilation and axiom checks were separate.

The formal reading identified two reproducibility issues. The proof of the finite table lemma now attributes the rounded residual and jump maxima to the Python replay. Lean verifies the stated tolerances and both bounds on the correction sum. The reproduction instructions specify Python 3.8 or later because the separate envelope check uses `math.comb`. The tests ran under Python 3.14.7.

## Exact calculations

* [Finite replay](anc/check.py) · [Output](verified/check.txt). The 212 records run from four through 215 draws, with 67,734 interior intervals and 212 forced intervals. The three predecessor rows contribute to the same forced line before its balance is tested. The largest absolute residual is at most $2485\cdot10^{-15}$, and the largest one-sided jump is at most $1196\cdot10^{-15}$. The [Lean tests](../monotonicity/lean/Prophet58/TrioTest.lean) use $10^{-10}$ and $3\cdot10^{-12}$, respectively. The first sixteen records have a tighter bound on the sum of the corrections. The shorter infimum at three draws is exactly one.
* [Raw envelope calculation](anc/envelope.py) · [Output](verified/envelope.txt). This calculation uses binomial tails and direct minimization at every partition point. It omits the adjacent line corrections and evaluates 28,990,576 lines. It encloses $3(v_3-v_4)$ strictly between $0.126141721450$ and $0.126141721456$. Both methods place the smallest certified scaled lower bound at the first comparison.
* [Profile replay](anc/profile.py) · [Output](verified/profile.txt). Starting at $T=215$, the comparison uses 216 time intervals, three functions, 97 spatial nodes and both time endpoints. There are 125,712 inequalities. A [second implementation](audit/vertices.py) reads the Lean constants and checks the inequalities with rational arithmetic, including 5,161 distinct triples for the clock and jump. The [root value](verified/vertices.txt) is $45265631/240000000$. The [time proof](../monotonicity/lean/Prophet58/StripTime.lean) covers a step crossing a knot. The [spatial proof](../monotonicity/lean/Prophet58/StripSpace.lean) and [move inequality](../monotonicity/lean/Prophet58/StripMove.lean) cover the intervals between nodes and the unbounded continuation.
* [Negative controls](audit/challenge.py) · [Output](verified/challenge.txt). Ten altered inputs failed the checks. The changes target the affine corrections, balance, interval order, forced height, root, convexity, jump and logarithm bounds. All 212 finite enclosures are compatible with the [earlier three-choice calculation](../three-choice/).

## Stronger comparisons that fail

For the uniform distribution on $\{0,1,2\}$, the ratio increases from $84/89$ to $698/737$ between six and seven draws. The theorem compares worst-case values.

Matching the prophet's expected count at each layer can also increase the ratio. Start with five draws and upper tails $1/10$ at two and $9/10$ at one. For six draws, upper tails $1/12$ and $167/200$ give strictly smaller expected counts at both layers and a strictly larger optimal reward. The count is continuous and strictly increasing in each layer probability, from zero to three. Matching both original counts therefore increases the six-draw tails and preserves their order. The online reward is monotone under this increase by the Bellman recursion. The denominator after matching is unchanged. [Exact calculation](audit/transport.py) · [Output](verified/transport.txt)

## Formal verification

The [project](../monotonicity/lean/) pins Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its [acceptance log at the three-choice revision](https://github.com/nazeeh111/open-mathematics/blob/2124971ab3bb82292b6b16fdc2c9a9041431c4df/problems/22-multi-unit-prophet-inequality/monotonicity/verified/lean.txt) includes 225 axiom reports. The [standalone project](arxiv.tar.gz) checks a further [48 reports](verified/lean.txt) in the extracted source tree. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no problem-specific assumptions or proof holes in the final theorem. The direct envelope decimals, numerical search and fixed-law counterchecks lie outside that theorem.

The 51 generated modules are recovered from the input records and profile constants. Packaging and the repository test compare the regenerated sources byte for byte with the checked declarations. For the application check the archive was extracted into an empty directory and all generated sources were rebuilt. All 170 imported project sources matched the pinned repository build byte for byte. The extracted `Check.lean` ran against those compiled modules, with dependency revisions and tracked sources checked separately.

## Publication files

The [submission package](arxiv.tar.gz) contains the [amsart source](three.tex) and 131 ancillary files. Two clean extractions, each with three pdfLaTeX passes and shell escape disabled, produced the same [18-page PDF](three.pdf). All rendered pages were inspected. Every changed page was checked again after revision. The final builds have no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `three.tex` | `15fd5ccd655241d032a91a8379f62cfc4742e87501d1c537b4dd37416d6f99c2` |
| `three.pdf` | `d55709426006fceb44c4abf3b41dc8cdc069d9bde7c75c3e53f3e320ff1df3be` |
| `arxiv.tar.gz` | `dcbc6d0cff65808f9f9f11670b3afec4812e8230f393bf0dd4bed6a798751b2c` |

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58, specified the original known-law model, directed the order of the investigation and required a shared-separator argument, a uniform transfer, exact tests of possible comparisons and independent verification. He directed the formalization and publication work. OpenAI Codex developed the proofs, produced the certificates, wrote the manuscript and programs, formalized the theorem and conducted the internal reviews in separate contexts. The work has not been submitted to arXiv or externally refereed.
