# Verification of the all-horizon two-choice theorem

## Claim

[Theorem 1.1](two.pdf) proves $v_{2,T}-v_{2,T+1}>1/(500T(T-1))$ for the two **infima** at every $T\ge2$. It gives a gap greater than $1/(500(T-1))$ above the infinite-horizon limit. This is stronger than the [earlier bound](../two-choice/transfer.pdf). The [general proof](../monotonicity/) covers every capacity by a different numerical argument.

The law is fixed during a run, known to the policy, and may vary between horizons. The policy optimizes the expected sum of at most two observations. The prophet's reward is the expectation of the maximum over two-element subsets. The online and offline expectations are taken before division.

## Independent readings and replays

Two fresh internal readings used a fixed snapshot of the statement, manuscript, data, checkers and formal sources. Both reconstructed the integer checks and the terminal constants. One checked separation, the ordinary-law approximation, the conditional deletion rule and the stopped entropy proof. The other compared the integer witnesses to all 19 generated Lean modules and the formal statements to the original experiment. These readings are internal verification. They imply no external review or catalogue acceptance.

* The coefficient of the forced variable in the allocation counts an entry with two slots twice. Dividing by the reciprocal optimum gives a unit flow. The approximating short spike at the origin represents escaped mean by ordinary distributions.
* The simulator knows whether deletion is pending. The conditional probability $y/M$ conditions only on the virtual decision history. At $y=\eta$ the pending row has no real observation, and below that point clipping increases real mass at unchanged acceptance mass. The shorter problem permits the unused slot on forced deletion.
* Independent small-horizon calculations motivated the [five-decimal data](anc/small.py) in Section 7.1. Integration of the density as a polynomial and comparison with **every** line at each assigned interval endpoint give drops exceeding $0.066299$, $0.026452$ and $0.014136$ in the first three steps. See the [exact residuals](verified/small.txt). Lean separately uses [analytic estimates](../early-steps/).
* For the 251 infima at horizons 5 through 255, both readings reproduced all [extrema](verified/check.txt), including minimum scaled spacing $3094828775619/8000000000000$ at 107 draws. One used the rejection tail $M(1+(M+1)t)(1-t)^{M+1}$ in place of the accepted-mass formula and subtracted from the total. The [older solver](../two-choice/search.cpp) was rerun through 255. The [comparison](audit/compare.py) found intersecting enclosures at all 251 horizons. The new proof verifies both sides directly.
* The [search](audit/propose.cpp) and [linear program](audit/propose.py) reproduced the submitted 2,457,171 bytes of inputs on this platform. Exactly 34 horizons use positive downward corrections. At 104 draws the uncorrected difference $L_{201}-L_{35}$ at the common endpoint exceeds $2\cdot10^{-5}$. The [negative tests](audit/challenge.py) reject removal of that correction and eight other corrupted inputs. See the [output](verified/challenge.txt).
* In the infinite range the strict affine test for $C>0.319$ has slack $11797/25400000$ at $M=254$. All 321 rows pass the power and slope tests. The last row has zero increments, giving constant continuation. The [rational calculation](anc/tail.py) gives $C-Z>54801/27020000$, which exceeds $1/500$ by $761/27020000$. See the [terminal values](verified/tail.txt).

## A separate failed comparison

Matching the prophet's expected count at every layer need not improve the comparison of individual laws, even for two choices. Write $B_n(t)=\mathbb E\min(2,\operatorname{Bin}(n,t))$. Take the law on $0,1,2$ with upper tails $1/10$ at 2 and $9/10$ at 1 for four draws. For five draws replace the two tails $t$ by $B_5^{-1}(B_4(t))$. The transformed law exists since the polynomials are continuous and strictly increasing from zero to two. It has the same prophet expectation.

The new tails exceed $2/25$ and $829/1000$, respectively, by the [exact count comparisons](verified/layers.txt). For these rational lower tails the five-draw online reward exceeds the original four-draw reward $229/100$ by $64345841783/25000000000000$. The Bellman recursion is monotone in the reward law under stochastic dominance, by induction using the maximum of the two continuations. Thus the online reward also increases for the matched law. Run `python3 -I -B audit/layers.py` to verify the [arithmetic](audit/layers.py). This check, like the earlier [one-choice example](../coupling/README.md#matching-prophet-values-at-adjacent-horizons), tests a proposed comparison rule. It leaves both infima free to be smaller.

## Lean verification

[PairComplete](../monotonicity/lean/Prophet58/PairComplete.lean) imports [PairFinish](../monotonicity/lean/Prophet58/PairFinish.lean) and [BandData](../monotonicity/lean/Prophet58/BandData.lean). In particular the coverage hypothesis in the assembly theorem is discharged. `Prophet58.IID.two_choice` proves the stated strict gap. The statements `two_seeded` and `two_limit` give the seeded and limiting versions. [Check.lean](anc/Check.lean) also proves `direct_drop` using measurable sets invariant under changes of the unseen suffix.

The [repository check](../monotonicity/lean/verify.sh) validated [156 axiom reports at the two-choice revision](https://github.com/nazeeh111/open-mathematics/blob/ba31b0dcb2da8f3d722a94ad6945b9cd59b1e97b/problems/22-multi-unit-prophet-inequality/monotonicity/verified/lean.txt) with no warnings. The numerical tests for the two-choice theorem are reduced in the kernel. The proof uses neither native decision axioms nor unproved problem-specific assumptions. The axiom lists contain at most `propext`, `Classical.choice` and `Quot.sound`. Section 7.3 of the paper distinguishes the inequalities verified in Lean from additional diagnostic calculations and numerical search choices.

The [isolated replay](verified/lean.txt) checks 32 signatures and axiom dependencies for the two-choice proof. An exploratory run used a working cache reporting a modified Mathlib checkout. For the clean replay the project was extracted without compiled project files. The nine dependency repositories were checked against the pinned manifest, including the unmodified Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The build regenerated 19 modules, compiled the entire 116-module dependency closure, checked the application file and compared every Lean module with the repository copy. All reports passed. The project needs no general-capacity output tables.

## Publication files

Nazeeh Abdul-Hadi recorded in [revision 81a59f8](https://github.com/nazeeh111/open-mathematics/commit/81a59f8e7696eb99922a8192f31dbc5bd712c091) that Fang’s comparison with the limit motivated the first-order comparison. The pinned citation in [the README](README.md) points to that revision. The current [amsart source](two.tex) retains that sentence in Section 1.1 and adjusts one line break in Lemma 3.1. The mathematics is unchanged.

The [submission archive](arxiv.tar.gz) was regenerated from the revised source. All 109 ancillary files match the earlier package byte for byte, including the Lean proofs, statement, tests and data. Two clean extractions with three pdfLaTeX passes each, with shell escape disabled, reproduced the same [17-page PDF](two.pdf). The final logs have no warnings or box diagnostics. All 17 page renderings were inspected. The layout adjustment changed only page 7, which was checked again after rendering.

| File | SHA-256 |
| --- | --- |
| `two.tex` | `e475487b7ec3e8d959906d2825fe5c05e01fbd45e27edbebdafd257ee6e71d5a` |
| `two.pdf` | `03d53c418a8df7160946ecacaf353c442643029bfb3739cc5d2ceef1f029146f` |
| `arxiv.tar.gz` | `f8268b6f3513287a76f5838d7604c81fac40e40284ea1d5ae134651c219069e8` |

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58, specified the model, prioritized every two-choice horizon and directed the search for a uniform comparison and checks against both infima. He set the proof, verification and publication requirements. OpenAI Codex developed the estimates and proofs, wrote the manuscript, programs and Lean formalization, and conducted the internal reviews in separate contexts.
