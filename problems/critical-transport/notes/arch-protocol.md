# Prediction for a crossing problem with no fitted amplitude

Use the strip and normalization of [Critical strip-crossing mass on the honeycomb lattice](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf), Section 1.1 and Lemma 5.2. This test is about **arches**, which return to the boundary where they start. The previously published new polymer transfer counted **bridges**, which reach the opposite boundary. We know those bridge masses through height 16, together with other measurements from this project. We have not evaluated the monic arch polynomials or the large-strip arch moments in this test. No fitted quantity enters the formula.

For a strip of $N$ triangular bands, let $m_N$ be the first horizontal moment of arches returning to the right of their source. The displacement unit is the pitch between two bottom ports. Our prediction uses $\eta=\sqrt2-1$ and $\theta=3\sqrt3/4$.

$$
\lim_{N\to\infty}\frac{m_N}{N^{3/4}}
=\frac{\eta}{\pi}\,2^{-5/4}\theta^{-1/4}
  [-\Gamma(-1/4)]\sqrt{\pi}
=0.45112843079865\ldots
$$

The coefficient comes from matching two equilibrium measures at a hard edge and evaluating a Mellin integral for a Laguerre reference law. This is a proposed mathematical result for verification. The existing two-sided estimates for $m_N$ alone do not imply it.

Use the monic polynomial characterization in equations (32), (36) and (37) of the linked preprint. The primary checks will be at heights 8, 16, 32, 64, 128 and 256. Record their individual ratios, and independently compare the finite differences $(m_{2N}-m_N)/((2N)^{3/4}-N^{3/4})$ wherever the heights are available. The primary numerical targets are relative error below 2% for the raw ratio at 256 and below 0.5% for the final difference. Those tolerances are heuristics, with no theorem on how soon the asymptotic law sets in. Report misses. Keep numerical error separate from finite-size error and check small sizes by an independent path transfer.

A second prediction concerns the previously measured bridge masses $B_N$. The return moment should obey $(m_{N+1}-m_N)/B_N\to\lambda_*$ for a finite positive constant. Its value has not been inferred here. This comparison is retrospective and does not enter the first test.
