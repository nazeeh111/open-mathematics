# Two selections at three and four draws

**Partial result, 2 December 2026.** For the optimal adaptive online reward relative to the expected sum of the two largest iid draws, the worst-case ratio falls strictly between horizons three and four:

$$\mathrm{val}(2,4)<0.908156<0.9328\le\mathrm{val}(2,3).$$

The right endpoint applies to every admissible law. The left endpoint comes from optimizing over every admissible policy on an explicit five-atom law. The values at either horizon need not equal these certificates. The universal adjacent-horizon question remains open here.

[Two-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact finite characterization and single-unit baseline](characterization.md) · [Status audit](status.md) · [Review and replay](review.md) · [Pilot ceiling](PILOT.md)

The [three-draw proof](lower.md) uses a single quantile policy simultaneously across all reward levels. The [four-draw proof](upper.md) evaluates optimal Bellman decisions and the exact prophet benchmark. Nazeeh Abdul-Hadi chose the problem, fixed the model, and directed the pilot, verification and publication criteria. OpenAI Codex developed and internally reviewed the certificates, code, formal arithmetic and manuscript. No external validation has been obtained.
