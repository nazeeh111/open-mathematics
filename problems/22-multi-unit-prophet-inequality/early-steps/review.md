# Verification of the first three horizon increments

## Scope

[Theorem 1.1](early.pdf) concerns the actual infima over known nonnegative i.i.d. laws of finite positive mean. The numerator optimizes a sum of at most $k$ irrevocable choices, and the prophet uses the sum of the largest $k$ observations. The law is free to change between horizons. The first bound follows from the three-point witness in [the general paper](../monotonicity/monotonicity.pdf). The new cost and moment estimates for the next two bounds use no large table of horizon cases.

The proof treats the threshold labels as auxiliary random variables. Fixing the independent private seed leaves an online rule. In the deletion step the simulator knows its own pending status. The quantity $y/M$ is the posterior given only the history of virtual decisions. In particular, two histories with the same numbers of choices and rejections can require different conditional rules.

## Independent checks

Two fresh internal readings used fixed copies of the manuscript, checker, target statement and relevant formal sources. One examined the infimum, stochastic construction and boundary cases. The other reconstructed the polynomial inequalities and compared them with the Lean expressions. Both reproduced all eight Bernstein bounds and all four coefficient sums by rational interpolation. The second also matched the 72 Bernstein coefficients and 59 shifted partial sums in the Lean source.

* At $M=2$, $y=1/2$ and rejection probability $3/4$, the clipped branch has real acceptance, real rejection and deletion probabilities $1/4,1/2,1/4$. Among the real observations the acceptance cutoff is $1/3$. Endpoint tests also covered $y=0$, $y=M$ and the equality between $y$ and the rejection probability.
* The three exceptional stopped moments are $25/81$, $157/512$ and $23693/78125$. The first strict comparison uses $\exp(1.167)<81/25$. Replacing the exponential by a weak inequality at that rational endpoint loses the strict conclusion of that test.
* The [standard-library checker](audit/check.py) passed the 128 direct stopped-recursion comparisons through capacity 64. A separate reconstruction also tested the formulas through capacity 149 and at 314. The proof for unrestricted capacities uses the finite path decomposition, bounds on logarithms and exponentials and the coefficient identities. The checker rejects a proposed reduction of the last payment bound to $0.15$ by evaluation at $t=1/2$.
* The law uniform on $\{0,1,2\}$ gives $117/125<16/17$ from four to five observations for two choices. That fixed-law increase is compatible with Theorem 1.1.

The final text clarifies conditioning, the strict exponential bound and the file name in the submission archive. These internal readings do not imply external peer review.

## Formal verification

[Prophet58.IID.early](../monotonicity/lean/Prophet58/Early.lean) proves the conjunction with the constants, inequalities and indices of Theorem 1.1. `IID.adjacent_early` gives the general paper's margin throughout $k\le T\le k+2$. Both statements were checked from a direct import of `Prophet58.Early` and in the full pinned Lake project. The direct import excludes the output tables. The reported axioms for each are `propext`, `Classical.choice` and `Quot.sound`. The [complete record](../monotonicity/verified/lean.txt) includes the signatures and the axiom reports.

The formal construction of the labels uses a positive functional and a representation theorem. The paper gives a shorter separation argument. The formalization proves the results themselves without requiring the paper, the Python checker, an assumed optimizer or an unproved problem-specific fact. The verification of the later steps in the [all-horizon proof](../monotonicity/) has a [different scope](../monotonicity/lean/).

## Publication files

Two clean extractions of [arxiv.tar.gz](arxiv.tar.gz) gave the same 12-page [PDF](early.pdf) after three pdfLaTeX passes with shell escape disabled. The final logs had no warnings or box diagnostics. Each page was inspected after rendering. Unchanged pages were compared byte for byte with the inspected images. The file `anc/check.py` from each extraction matched [audit/check.py](audit/check.py) and reproduced its output. The SHA-256 of the PDF is `1382519305107e60a250f944232bd72fe99c6b03542fc3e9dc37653d28512937`.

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58, specified the original stochastic model, directed the investigation of a uniform comparison and required independent checks, formal verification and publication-quality sources. OpenAI Codex developed these estimates, wrote the proofs, software and formalizations, prepared the manuscript and conducted the internal reviews in separate contexts.
