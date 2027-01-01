**Packet** `45033ecde6f453cc891732f6b4e6fa3f8969a7de45ab403b55cb96662bf05411`

**Snapshots read** `BRIEF.md`, `paper/map-balljets.tex`, `paper/map-anydisk.tex`, `paper/map-cloak.tex`, `paper/map-jet.tex`, and the Green pairing in `paper/map-twin.tex` lines 51–90.

**Verdict.** The three-dimensional argument supports a uniformly separated, nonball rival for any finite set of angular values or jets of one fixed plane wave at one fixed frequency, uniformly over compact positive size intervals. I found no blocking or major mathematical defects.

**Minor clarifications**

- `map-balljets.tex` lines 5–7. Say “the ball’s values at any prescribed list of at most \(N\) receiver directions.” Restrict the adaptive conclusion explicitly to protocols querying these angular values or finite jets with the same incident field and frequency. The proof matches the ball’s transcript. It gives no conclusion for arbitrary scalar functionals of the complete pattern or changing illumination.
- Lines 67–79 and 107–110. State that the rank argument uses distinct receiver points, one chart per point and one derivative per multi-index. Repeated queries at the same point can be consolidated using the highest requested order. Raw repeated rows are dependent. The later construction already takes a basis of their span, so the theorem is unaffected.

**Independent checks**

- Lines 11–56. The radial Wronskian gives the factor \(-i/(2s)\). Substitution of \(b_n\) reduces the summand to \((n+1/2)(is)^nP_n(x/(is))/((2n-1)!!b_n)\). Collecting degree \(r=n-2j\) recovers the displayed gamma quotient and its positive sign. The beta integral gives the shift \(e^{-u/2}\) and the inverse coefficient at \(r+2j\) gives \(e^{-2ju}l(u)\). The arbitrary-rate tail estimates and eventual sign of the discrepancy follow. A separate floating-point comparison of the spherical Hankel recurrence against the gamma series through degree 64 at 35 inputs gave maximum error \(2.98\times10^{-12}\) after dividing by \(\max(1,|Q|)\).
- Lines 60–85. The complex curve is real on the stated circle. The tangent symbol survives a generic frame because its restriction with \(b=\theta\) tests every real tangent direction. The two evaluations give the same exponential rate \(s p\cdot a+h_- - h_+\) for both dark factors. The forward-only case retains the \(L^{-d}\) Cauchy contraction, and the order-zero argument transfers directly.
- Lines 89–112. The simplex Jacobian yields the stated Kergin remainder. Uniform boundedness and orthonormal restriction preserve independence in the weak-star limit. Taylor cutoff gives support on finite jets, so colliding configurations cannot lose rank. The integrated kernel bound survives two shape derivatives by differentiated tangency.
- Lines 112–115. The high-mode projection has norm at least \(r/2\), whereas a nearby sphere has high-mode projection \(O(r^2)\). The radial maximum gives Hausdorff separation at least \(r/(2\sqrt{4\pi})\) in unit lengths with ordinary surface measure. The deterministic transcript follows by induction, including stopping.

**Limits.** This result leaves the full-pattern uniqueness question in `BRIEF.md` unresolved. I reviewed only the frozen packet and did not independently audit the external references. No files were changed.
