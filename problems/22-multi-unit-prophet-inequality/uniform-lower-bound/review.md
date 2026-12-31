# Verification of the uniform lower bound

**Correction, 31 December 2026.** The historical second rectangle program read part of its left extension before filling it. Use the [corrected archive](../horizon-comparison/arxiv.tar.gz) for a new replay. The [exact counterexample to the old local calculation](../horizon-comparison/correction.md) explains the error. Recomputing the stronger proof changed 323 upper bounds and preserved its conclusion. The first program is unaffected. The earlier files and records below are retained for comparison.

## Statement and status

The [preprint](reach.pdf) treats [ORdős Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json). The law is known, nonnegative and i.i.d. with mean in $(0,\infty)$. Decisions use the observed prefix, possibly with private randomization. The prophet denominator is an expectation of the sum of the top $k$ draws. An optimal online expected reward is taken before forming the ratio and taking the infimum over laws. This is done separately at each horizon.

The assertion at all capacities is a computer-assisted preprint claim. The earlier [all-horizon proof](../monotonicity/) uses coefficient $1/1000$. The [fourth-degree loss bound](../stopped-moment/) gives $23/20000$. This paper obtains $1/400$ by keeping that loss bound and tightening the deletion estimates. The [large-budget proof](../gaussian-comparison/) and the [long-horizon proof](../long-horizons/) have different formal ranges and constants. [Fang](https://hexagonmath.org/pdf/2612.00548v1) compares finite two-choice values to the limit. [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) give the finite coverage method and discuss the infimum over horizons. The distinction matters because a sequence can stay strictly above its limit and still have local increases.

## Shared history and the two-choice calculation

The [threshold dual](../threshold-duality/) produces the cutoff tree at the true longer guarantee. A common conditional probability of a pending deletion at each history is part of the [transfer](../monotonicity/). It supplies a single gain valid for every shorter law. No extremizing law or limiting optimizer is assumed to exist at a finite horizon.

Separate Codex readers worked on fixed copies without the earlier conversation. These were internal checks. The reader covering Sections 1–4 and 8 reconstructed the reward comparison and tested 1,190 transitions and four atomic laws. The small and large two-choice arguments meet at $N=255,256$. Recalculation of the 321 earlier finite rows and of the new infinite range gave the tangent intercept $8253/3200$ and the surplus lower bound $2071/560000$ in the latter range. The reader also regenerated the seven affine grids, checked the ray estimates and verified the telescoping correction. Section 2 now states explicitly why the cited Bellman calculation applies for $M\ge2$.

The finite obstruction reader independently obtained $0.370566760957\ldots$ and $0.370587184115\ldots$ in the two directions at $(k,M)=(5,17)$. The [backward](anc/cutoff.py) and [forward](anc/alternate/cut.cpp) programs enforce both quoted lower tests. The uncharged control permits more than five selections. The [charged calculation](verified/check.txt) instead certifies a cost below $0.354$ for the calibrated policy. Direct integration of the beta density and a full-grid calculation reproduced the validity of that certificate. Both final assembly tests require the stronger singleton bound and the stated uniform margin.

## Separate comparisons from finite proposals

The [law replay](audit/finite.py) uses the primal grid, threshold locations and weights from the [old searches](../ordered-cuts/finite-search/). It ignores reported objective values and word labels. At the longer horizon it rounds **reward increments** to form an actual finite law with integer rewards. The resulting law is the object of both expectation calculations. Its online value follows by an integer Bellman recursion. Its prophet value is the sum of the layer increments times expected capped binomial counts. Rounding the resulting ratio upward gives an upper bound on the longer infimum.

At the shorter horizon the grid defines visit probabilities. Each visit prescribes an upper quantile, randomized within any atom. Its coverage of a layer of tail mass $q$ is the smaller of the prescribed quantile and $q$. Divide the unit interval at all distinct decision probabilities. On each interval $[a,b]$ the coverage is affine. At $q=(1-x)a+xb$ sample each success probability independently as $b$ with probability $x$ and as $a$ otherwise. Conditional on exactly $i$ choices of $b$, the expected count capped at $k$ is the $i$th degree-$n$ Bernstein coefficient of the prophet polynomial on this interval. Replacing one $a$ by $b$ adds $b-a$ times the probability of fewer than $k$ successes among the other trials.

The test subtracts the proposed ratio times these coefficients from the corresponding coefficients of the affine coverage. It checks nonnegativity, subdividing at the midpoint where necessary. Integration over layers proves the bound for every shorter law. The [output](verified/finite.txt) covers 162 pairs, 16 with two choices, using 9,478 intervals and 9,482 final pieces. Each recorded difference is strictly above the claimed radical by an integer square test. A negative control rejects a polynomial with positive endpoint values and a negative midpoint. The program also reconstructs a three-atom law for which the two-choice ratio rises from $117/125$ at four draws to $16/17$ at five. This illustrates why a fixed law cannot decide the question about infima.

A separate internal reading reconstructed the longer laws and checked the shorter policies by tangent bounds and direct binomial convolution. In the first replay only $(2,17)$, $(2,22)$, $(3,19)$ and $(4,21)$ required subdivision in the Bernstein test. A check of the exact index set now rejects a substitution that preserves the number of pairs. The replay after this change reproduced the recorded output byte for byte.

The [second replay](verified/single.txt) forms the longer law using only the proposal at the shorter horizon. The same shorter record supplies the policy, while the longer Bellman recursion and prophet computation use one additional independent draw. Thus no numerical optimization at the longer horizon is required for these comparisons. All 162 signed gaps still pass. In this mode 13 intervals require subdivision, giving 9,491 pieces. The resulting universal lower bound is larger on 146 pairs. Each corresponding upper bound is also larger, so the two outputs serve different purposes. This finite test does not assert that an optimizing law can always be reused.

## Arithmetic and coverage

The [first rectangle calculation](anc/rectangles.cpp) uses differences of binomial shortfalls with outward rounding. The [second](anc/alternate/rect.cpp) uses truncated beta first moments, a separate inversion for the jump and separate upper rounding of nonnegative coefficients. The input rectangles and proposed fee knots are shared. On the union of the two required ranges, one [assembly program](anc/check.py) fixes $M$ and the [other](anc/alternate/independent.py) fixes $k$. The required count is $198080628$ distinct pairs. The files [rows](verified/rows.txt) and [second rows](verified/second-rows.txt) include the two costs and corner quantities. The corner conversion uses the lower-left endpoint and the monotonicity of the allowance in both variables.

The [first continuous calculation](anc/bands.cpp) uses divided differences. The [second](anc/alternate/tri.cpp) uses the distribution function of the triangular integration kernel. The proposal code is shared. Each program performs its own integer enclosures. The [first](verified/regions.txt) and [second](verified/second-regions.txt) records cover the same 39 small-capacity ranges and 19 two-variable regions. The [domain construction](anc/alternate/domains.py) independently checks the unbounded coverage. The acceptance tests use integers even where the inputs were proposed by floating-point calculations.

Two fresh internal readers independently checked the proofs against the programs. Both reproduced the four minima in Table 2 and the count of 373,891,935 pairs in Corollary 9.3. The rectangular review checked the cutoff and charge calculations across all 21,118 rows, constructed fresh grids for rows 3,078 and 4,444 and checked the signed bound for a nondecrease. Section 9.5 now repeats the multiplier from (6.2) explicitly. The continuous review checked the 39 cutoffs in each implementation, the coverage by 19 larger regions and all 116 charges. It compared 7,860 coefficients of test profiles using the two formulas. The readers used selected local checks. The complete local computations were performed separately in the project.

Row 4,444 has the least normalized rectangular margin in both computations. The [assembly audit](audit/assembly.py) encloses each rectangular margin using integer square roots on a grid of spacing $2^{-120}$. It separates the least from the second least and checks that both endpoints round down to the same billionth. The four recorded lower bounds on $(C-Z)/D$ are $0.002500096$ and $0.002500272$ on rectangles and $0.002534441$ and $0.002526289$ on continuous regions.

The [mutation tests](audit/assembly.py) use the actual two assemblies on both sets of records. They include a singleton that passes the older shifted margin and violates the printed bound, a failed corner, omitted rows, a positive but insufficient regional margin and other coverage changes. See the [results](verified/assembly.txt). These checks do not replace the local recursions.

## Lean scope

With $M=n+1-k$ and $D^2=kM/(n+1)$ the [direct statements](anc/Check.lean) prove the $1/400$ inequality under the disjunction

$$
 k\le4\quad\text{or}\quad M\le12\quad\text{or}\quad k\ge44M\quad\text{or}\quad D\ge73.
$$

In particular the two-choice comparison holds in Lean for every $n\ge2$. The formal application includes the original product laws, the optimal reward and the top-$k$ sum. A second formulation allows an independent random seed. The [49 reports](verified/lean.txt) include three direct applications, 13 earlier dependencies and 33 new declarations. The only allowed axioms are propositional extensionality, classical choice and quotient soundness. The [application](verified/pin.txt) and [source](verified/sources.txt) checks reject omissions and substitutions.

A fresh internal reader reconstructed both policy formulations, the parameter split and the dependence on the earlier estimates. The reader checked the 455 project files against their inventory and all 49 axiom reports. This review identified a distinction in Lemma 4.1. Its mathematical proof gives strict increase of the allowance. The Lean proof uses and proves the weak comparisons in both coordinates. The formal scope in the preprint has been corrected accordingly. The change affects no mathematical assertion or proof object.

The finite obstruction and the two cost calculations in Sections 5–7 use mathematical proofs and integer arithmetic outside Lean. The [nondecreasing comparison at corners](../monotonicity/lean/Prophet58/ReachMono.lean) is included in Lean.

## Publication files

Two separate extractions of the 479-file submission archive gave identical 20-page PDFs after three pdfLaTeX passes with shell escape disabled. Every rendered page was inspected. The final logs have no warnings or box diagnostics. The archive includes the source, C++ and Python input, the direct application and the 451 local proof modules in its import closure.

| File | SHA-256 |
| --- | --- |
| `reach.tex` | `2a601ad3a7f7f14306136510c186f610402bd63e8f30d4bf692ab886ba559647` |
| `reach.pdf` | `1be27eacfccd3e3f8328f723f870836d9da21533f9c7342d1acaec4e8e28c7e1` |
| `arxiv.tar.gz` | `451657fd5cec748fae0657170f03a11bd07a3b6eda67d730d83d4d42d5d062a4` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
