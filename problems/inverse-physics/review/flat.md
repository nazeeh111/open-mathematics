**Bounded review complete. I found no consequential error in the simple-pole transfer lemma or its three corollaries.** One minor clarification would make the logarithmic-sheet argument more precise.

**Packet** `25c756cb54b4b5f49a2c56e5a97d80730b29f9eed2dee620965c116e98fddcaa` passed snapshot integrity verification. I read `BRIEF.md`, `paper/local-flat.tex`, `paper/local-intro.tex`, `paper/map-transfer.tex` and `paper/map.tex`.

**Reconstruction and checks**

- `local-flat.tex` lines 30–62. The normalized transforms continue together along each corresponding path avoiding zero. In physical coordinates a spectral obstruction at \(p\) corresponds to one at \(p/c\). Direct integration gives \(P=T_0-T_1/p\) and \(Q=T_0-(qT_0-a_0(0)-T_1)/p\), confirming both diagonal identities and the sign of the recurrence.
- Lines 65–89. The coefficients of \(P,Q\) in \(q'(u)T_j(q(u))\) are exactly \((-\lambda/u)^j,u^j\). They remain holomorphic when the roots coincide at \(u=\pm i\kappa\). The factorial bound on the remaining coefficient and the kernel estimates justify normal convergence. The finite integral has the stated positive orientation. Local Volterra inversion works in either direction, and simple poles force opposite residues because the integral grows at most logarithmically.
- Lines 19–28 and 92–101. Turning the integration ray according to the sign of the imaginary spectral coordinate gives the required uniform strip estimate. Fourier inversion after subtracting the starting value, contour displacement and the sector maximum principle establish type zero on every fixed lifted sector. At \(c=1\) both incident residues are indeed \(e^{i\kappa(2r_0+d)}\).

**Minor clarification, lines 19 and 28.** A rotated transform retains the compact initial connector. A fresh transform on the new sheet agrees after applying the stated starting-point correction. For \(a(z)=\sqrt z\) starting at \(r>0\), one clockwise spectral turn gives \(-G(p)-2e^{pr}\int_0^r e^{-pz}\sqrt z\,dz\), while starting afresh on the next physical sheet gives \(-G(p)\). The difference is entire. Explicitly mentioning the connector in line 28 would prevent a literal equality reading. The existing argument already supplies the correction, so the conclusions stand.

**Independent numerical check.** For \(\lambda=1,r_0=8\), I used the exact solution \(e^{i(Z+W-16)}[1+(Z-W)^3-3i(Z+W)(Z-W)]\), whose zero graph has a nonzero analytic Laurent tail. Diagonal residuals were below \(2.3\times10^{-15}\). Recurrence residuals through order 13 were below \(4.6\times10^{-13}\). Doubling quadrature resolution twice reduced the maximum Volterra residual from \(2.38\times10^{-9}\) to \(9.30\times10^{-12}\).

This review covers the pinned local transfer argument. It does not establish the later global identification steps or the unrestricted smooth-obstacle claim. No project files were changed.
