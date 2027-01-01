**Repair verified. No unresolved mathematical error in the targeted scope.**

In `paper/map-trace.tex` lines 13–19, the upward shift now gives \(T-a_0/p\) after two derivatives. The corrected right side is \(Q_-a_0/p-2Q_+a_{-1}/p^3\). Both sides agree at \(p^{-1}\). At \(p^{-2n-3}\), moving the sources left gives \((2n+2)!\) times the original recurrence for every \(n\ge0\). The correction leaves the principal matrix unchanged and is holomorphic near every positive contact. Line 56 also resolves the distinction between joint continuation and the series at fixed \(x=B\).

I ran the pinned `proofs/maps.py` with assertions enabled. It exited successfully and reproduced `proofs/maps.json` byte for byte. The 2,574 Fourier equations cover dimensions 3–15 and indices 0–21, with 117 nonzero source pairs. I independently checked all 56,914 convolution weights for those ranges, including the boundary shifts. For the 1,470 transfer cases, the exact monomial coefficient is
\[
c_n=\frac{(-z)^n}{n!\prod_{j=1}^{n}(a+jz)}.
\]
I independently verified cancellation of the diagonal monomial and recovery of the other monomial in every case.

**Scope caveat, low severity.** The transfer test uses 1,470 parameter and order combinations. The scalar identity depends only on \(a/z\) and \(n\), giving 308 distinct pairs. The two assertions on line 100 are equivalent, and \(w\) cancels from the scalar recurrence. The reported case count is accurate. These finite checks support the algebra and do not verify analytic continuation.

I read all six files in packet `527de00bc4563a89761b88e0a368518c34d31dbf47ebcafdc11fbb97a66a795d` — `BRIEF.md`, `paper/map-energy.tex`, `paper/map-trace.tex`, `proofs/maps.py`, `proofs/maps.json` and `review/laurent.md`. No edits or outside inputs.
