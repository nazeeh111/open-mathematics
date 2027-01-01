**Packet** `dbe8b0c6805e4d6786d41cf95b07b20c36fa7b462bbf0949c5b195e5d161044d`

**Verdict — Pass with two minor clarifications.** I found no gap affecting the sampling bounds or the sharp exponent \(s/(s+2m)\), conditional on the full-pattern injectivity theorem in `paper/local-intro.tex`.

- **Low severity, `paper/pole-pair.tex` line 5.** Specify the common prefactor removed from the disk modes. After removing \(-2i/(\pi a)\), the sum of the nonzero modal magnitudes is \(O(v)\), where \(v=ka\). Relative to the zeroth mode, it is \(O(v|\log v|)\). Both establish nonvanishing for small \(v\). As a check, the first pair’s magnitude divided by \(v\) approached \(\pi\), while the same quantity normalized by the zeroth mode grew from \(9.95\) to \(73.98\) as \(v\) decreased from \(10^{-2}\) to \(10^{-16}\).
- **Low severity, `paper/pole-rate.tex` line 52.** Use “integral with respect to ordinary simplex volume” in place of “average.” For coincident nodes the divided difference equals \(G^{(l-1)}(c)/(l-1)!\). The stated volume already indicates the intended normalization. The bound and continuity are unaffected.

**Checks supporting the verdict**

- `paper/pole-rate.tex` lines 37–59 and `paper/pole-test.tex` lines 11–42. The uniform action on \(C^{2m-1,\beta}\) matches the collar regularity available for \(r\ge 2m\). The transpose layer argument separates distributions, and the Fourier argument eliminates tangential ambiguity. Smooth parameter dependence on the ordered-root strata and analyticity in each receiver setting suffice for the incidence argument.
- `paper/local-finite.tex` lines 14–29 and `paper/map-finite.tex` lines 27–31. The variation dimension is \(4r+3+4(m-r)+4m+2=2d-1\). The pair dimension is at most \(2d\). These support \(2d+1\) generic fixed quadratures, the \(d+1\) adaptive upper bound, and the \(d\) lower bound on open full-degree sets.
- `paper/pole-pair.tex` lines 3–21. The cutoff balance and the midpoint lower bound agree. Exact integer checks for \(m=1,2,3,4,5,12\) confirmed cancellation through order \(2m-1\), the coefficient \(\delta^{s+2m}\) at order \(2m\), and the support separation \(\delta^s/(2m)!\).

**Files read** `BRIEF.md`, `paper/local-finite.tex`, `paper/local-intro.tex`, `paper/map-cloak.tex`, `paper/map-finite.tex`, `paper/pole-pair.tex`, `paper/pole-rate.tex`, and `paper/pole-test.tex`.

**Limits** I reviewed only the frozen packet. I assumed the underlying injectivity theorem as directed. I did not independently verify external references, run a scattering solver, or assess the broader research contract.
