# Exact topology at constant conductivity

Fresh Stack+ review of parent 277772de49c91225db14ec30e190cc99d1e278e3f587699b4c103f98497b7f2c and child 21327932c5482cdf316f3a8df1244750e57784a4f1054b3f777c247a040380af. The reader verified the parent and checked the child proof. The response follows.

**No substantive proof defect found** in the parent or the additional paper/allcontrast.tex in the child.

The child theorem supports **every fixed positive conductivity other than one** for the disk-to-two-convex-pieces direction. The reverse bridge construction retains the discrete exceptional set.

- allcontrast.tex:16–27 gives the correct shape derivative. Subtracting the exterior normal stress from the interior stress gives \((\sigma-1)(u_{i,\tau}u_{j,\tau}+\sigma u_{i,\nu}^{\rm in}u_{j,\nu}^{\rm in})\). Differentiating the inverse supplies the minus sign.
- allcontrast.tex:52–73 gives a valid meromorphic induction. Substitution of \(K=-H-pK_1-pH_1\) recovers the displayed base case. Since \(K_1(dz)=K(z)\), the recurrence continues across the gap. The columns \(H(d^jz_0)\) span by accumulation at zero. The \(L^2\) trace excludes poles, and the insulating arc then forces every row of \(A\) to annihilate the current basis. I checked the algebra directly and sampled 1,372 scalar cases with both contrast signs.
- The parent reflection signs, moment maximality, fixed-contrast inverse construction, Fourier test and nine-reading estimates check out. The three tight numerical bounds were below \(0.024699,\ 0.667001,\ 0.677084\), respectively.

**Low-severity clarity issue.** homogeneous.tex:23 should specify unit-background potentials. For negative contrasts, “support of the contrast” avoids confusion with “positive support” in electrodes.tex:38. Explicit definitions would resolve both ambiguities.

I reviewed the pinned proofs and named dependencies only. I did not independently reproduce the electrode experiments or assess the separate acoustic uniqueness question. No edits made.
