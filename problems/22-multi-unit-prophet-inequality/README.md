# Adjacent horizons in the IID multi-unit prophet inequality

**Partial result, 2 December 2026.** Nazeeh Abdul-Hadi selected ORdős Problem 58, specified the worst-case ratio over known iid laws and required a finite comparison with reproducible checks. The general inequality remains open in this investigation. The following comparisons are strict.

| Capacity and horizon | Comparison | Evidence |
| --- | --- | --- |
| One selection, every horizon | $v_{1,T+1}<v_{1,T}$ | [Scalar recurrence and balancing proof](single-unit.md) |
| Every capacity, from $k$ to $k+1$ draws | $v_{k,k+1}<v_{k,k}=1$ | [Three-atom argument](coupling/README.md#endpoint-pairs) |
| Every capacity, from $k+1$ to $k+2$ draws | $v_{k,k+2}<v_{k,k+1}$ | [Large capacities](near-capacity/README.md) · [Finite certificates](near-capacity/finite/README.md) · [Two-choice pilot](paper.pdf) |

Here $v_{k,T}=\mathrm{val}(k,T)$. For every other adjacent pair the [thinning theorem](thinning.md) bounds any increase by $(k+1)/(2(T+1)^2)$. Its positive error term leaves the sign open for $k\ge2$, $T\ge k+2$. [Research note (PDF)](adjacent-horizons.pdf) · [LaTeX](adjacent-horizons.tex) · [Verification scope and remaining question](adjacent-review.md)

The [one-rejection decision recurrence](one-rejection/recurrence.md) uses one scalar per time step. A separate [one-rejection characterization and rational certificate](one-rejection/README.md) places $v_{2,3}$ in $[0.9336531698,0.9336531699)$. A [compact finite-dimensional adversary](compact.md) gives an exact real-algebraic decision procedure for each specified pair. [Coupling obstructions](coupling/README.md) explain why optimizing independent thinning or matching prophet layers on individual laws falls short.

OpenAI Codex developed the mathematical arguments, generated the certificates, drafted the note and performed separate internal reviews. The Lean files cover specified steps. External peer review and a formal proof of the unrestricted conjecture remain outstanding.

## Earlier two-choice pilot

**Partial result, 2 December 2026.** For the optimal adaptive online reward relative to the expected sum of the two largest iid draws, the worst-case ratio falls strictly between horizons three and four:

$$\mathrm{val}(2,4)<0.908156<0.9328\le\mathrm{val}(2,3).$$

The right endpoint applies to every admissible law. The left endpoint comes from optimizing over every admissible policy on an explicit five-atom law. The values at either horizon need not equal these certificates. The universal adjacent-horizon question remains open here.

[Two-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact finite characterization and single-unit baseline](characterization.md) · [Status audit](status.md) · [Review and replay](review.md) · [Pilot ceiling](PILOT.md)

The [three-draw proof](lower.md) uses a single quantile policy simultaneously across all reward levels. The [four-draw proof](upper.md) evaluates optimal Bellman decisions and the exact prophet benchmark. Nazeeh Abdul-Hadi chose the problem, fixed the model, and directed the pilot, verification and publication criteria. OpenAI Codex developed and internally reviewed the certificates, code, formal arithmetic and manuscript. No external validation has been obtained.
