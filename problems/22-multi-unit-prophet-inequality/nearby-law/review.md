# How to verify the comparisons

[Reader’s guide](README.md) · [Paper](nearby.pdf) · [LaTeX](nearby.tex) · [Source package](arxiv.tar.gz)

## What is being compared?

At each horizon the player knows the nonnegative distribution of finite positive mean and may choose at most two i.i.d. offers. The numerator is the best expected reward using only the observed prefix. The denominator is the expected sum of the two largest offers. Tables and theorems compare these two expectations by division.

Theorem 1.1 fixes one law and tests its score against the **infimum at a different, fixed horizon**. [ORdős 58](../) compares two infima. These statements are compatible. A law can fail the eleventh test while another law still makes the eleven-step infimum strictly smaller.

## The proof in four steps

1. **Hold the distribution fixed.** A compact minimizing pair consists of a bounded body reward and a credit per live draw. Section 3 derives the cutoff at a price occupied by one state. The contact identity in (3.7) specifies the size of the jump. The curvature in (4.2) is an integral of squares. It is strictly positive for every fixed capacity.
2. **Find the first change.** The [finite identity](../extremal/increment.md) expresses this change as a weighted sum of errors minus a compensation. On compact intervals of regular heights, a left jump from one row contributes asymptotically half its size times the cell width. At the very last jump the corresponding factor tends to two thirds for two choices. Section 4 controls the endpoints separately. The sampling argument uses the [two-choice speed theorem](../adjacent-differences/differences.pdf).
3. **Move the center by three.** For two choices the ordinary distribution is obtained by raising a small fraction of the highest body rewards. With $d=m-n$, the limiting signed score difference after multiplication by $2P_2 n^2$ is $B(d-3)^2-Cd+e_*$. Here $P_2$ is the limiting prophet reward per draw for the normalized compact minimizers, $0.0626<B<0.065$, $0.3257<C<0.3258$ and $0<e_*<0.001$. Substitution gives negative values at 1 and 10 and a positive value at 11. The minimum is at 6. Localization excludes all offsets escaping this bounded range, including $m/n$ tending to zero or infinity.
4. **Rule out every competing law.** Normalize the prophet expectation at $n$ to $n$. Section 6 identifies the limiting contribution of the top $z/n$ fraction of an arbitrary nearly optimal law. Keeping only that fraction gives uniform control of the online recursion even when means diverge as $n$ grows. The second differences in (7.3) tend to $2B$. If the tests at 1 and 11 both succeeded, discrete convexity would force the third value to be at most $-1.0016$, while its lower limit from the infimum at $n+3$ exceeds $-0.9774$.

The conclusions are uniform for sufficiently large base horizons. The paper supplies no explicit onset. The ticket law in Proposition 2.1 is a separate, unconditional example at $n=4$.

## Numerical evidence and proof inputs

The primary [checker](anc/curvature.py) pins the [trial table](../adjacent-differences/anc/trial.txt) and [earlier checker](../adjacent-differences/anc/verify.py) by SHA-256. It replays the older bounds before applying shifted trial lines. The [second calculation](audit/alternative.py) reads the original table independently and uses a common convex hull, exact transition formulas with directed enclosures, different shifts and integral bounds on the rates. Both use the earlier analytic results on the limiting problem, including the bounds on the limiting ratio and visits. They share the paper’s analytic error estimates.

| Check | [Primary run](verified/curvature.txt) | [Second run](verified/alternative.txt) | Required |
| --- | ---: | ---: | ---: |
| Integrated error, ceiling in trillionths | 428 | 427 | at most 430 |
| First rate, ceiling in millionths | 332 | 292 | at most 340 |
| Second rate with weight, ceiling in millionths | 226 | 217 | at most 240 |
| First visit-weighted rate, ceiling in millionths | 60 | 57 | at most 85 |
| Second visit-weighted rate, ceiling in millionths | 179 | 136 | at most 185 |
| First time moment, floor in millionths | 112580 | 110129 | above 80000 |
| Diagonal term, floor in millionths | 97088 | 91798 | above 70000 |

The last two rows prove the ordering of the thinned and unchanged trials in Proposition 10.1. For the second check, the exponential bound uses $s=u/2^{70}$ and squares $(1-s)/(1+s)$ 69 times. For $0\le u<96$ the excess in the magnitude of the logarithm is bounded by $us^2/(3(1-s^2))$. Rounding down at scale $10^{54}$ contributes less than $2^{70}/10^{54}$ to the absolute error, since squaring on $[0,1]$ is 2-Lipschitz. Their sum is below $10^{-29}$. At $u\ge96$ use $e^{-u}<10^{-36}$.

The alternative error estimate integrates the primitive of each residual against changes in the visit probabilities. Their total variations are at most two and one, respectively. Only the second visit has a nonzero terminal value. For the lower bounds on the rates the program integrates over 700 subsequent cells and uses monotonicity and (9.6). This avoids the pointwise rate tests in the primary calculation.

## Formal scope

| File | What Lean 4.19.0 verifies |
| --- | --- |
| [Tickets.lean](anc/Tickets.lean) | The calibrated four-state certificate gives $0.90688<v_4<0.90689$. The twelve-ticket law has ratio below $v_4$ exactly at 5 through 9 draws, a unique minimum at 7 and a uniform lower bound above $0.907$ outside. The statements include the original infimum and independent seed spaces. [27 reports](verified/Tickets.txt) |
| [Window.lean](anc/Window.lean) | The discrete Taylor argument at fixed offsets, scalar interval arithmetic, passage from fixed-offset limits and a localization hypothesis to the two uniform sign patterns, and the obstruction for any endpoint from 11 onward under explicit inequalities. [20 reports](verified/Window.txt) |

The analytic inputs are stated as hypotheses for general real arrays. The signed asymptotics, the integral certificate and the full ten-horizon theorem are proved in the paper. The separate [two-choice theorem for the two infima](../two-choice-kernel/kernel/) has a full Lean proof for every horizon. It makes no use of the new paper.

The only reported axioms are propositional extensionality, classical choice and quotient soundness, with some results using fewer. The replay checks the two new files against the pinned compiled imports. The [instructions](anc/README.txt) explain how to rebuild the local project modules. Mathlib and the Lean toolchain are external dependencies.

## Reproduction

The source archive has one LaTeX source and 92 ancillary files. The table is encoded by third differences and recovered byte for byte in memory. The build uses standard `amsart`, five inline vector drawings and two tables. There are no external figure or bibliography files. From a repository checkout, run the following inside this directory.

```sh
python3 -I -B audit/package.py --check
python3 -I -B anc/verify.py
python3 -I -B audit/alternative.py
python3 -I -B audit/controls.py
python3 -I -B audit/chart.py --check
python3 -I -B anc/verify.py --sources
```

The primary arithmetic and Lean replay instructions also work from the extracted archive. The independent implementation, diagram and [negative tests](verified/controls.txt) are additional repository checks. The latter reject fourteen altered inputs in memory. The [ticket calculation](verified/bag.txt) uses two recursions for the online value and two evaluations of the prophet. It proves a weaker but sufficient interval for $v_4$ without relying on Lean.

## Attribution and review

The identification of moving ordinary nearly optimal laws for $k\ge2$ is a special case of [EDGE Public, Theorem R1](https://github.com/LUOLINGc325/EDGE-Public/blob/c436fcbc3bd14225617ca25ab60b2950278678da/papers/iid-multiselection-prophet-minimax/paper.md). The paper gives a direct proof of the needed implication, including credits and $k=1$. [Vázquez Velasco, Section 3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/0935a94b09d2933f408bdc0b854e8acc02c5f527/partials/r389-adjacent-prophet/PROOF.md) also uses the thinned law. Section 10 here compares its score with the unchanged law. See the [dated literature check](../status.md).

Nazeeh Abdul-Hadi selected the problem and model, prioritized the two-choice question and directed the comparison, certificate and formal verification work. OpenAI Codex developed the proofs, programs, illustrations and manuscript. Seven separate Codex reviews examined the analytic argument, the two independent calculations, the ticket law and the scope of the formal results. The revisions clarify the endpoint jump, cutoff convention, treatment of ties and hypotheses for the array results. The alternative calculation includes explicit checks of the weight divisors and the lower bounds before squaring. These checks are internal to the project. The manuscript is an unrefereed preprint.
