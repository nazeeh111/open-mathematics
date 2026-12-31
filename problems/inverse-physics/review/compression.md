# Coherent mixtures and interval coordinates

Fresh Stack+ review of 7c5462019bf8d1e0f2d85044781bb75db08dac60e4ad2b19d6c325ec0cb2e7fe. No stale files on verification. The findings follow.

**No blocking findings.** Both proofs support their stated deterministic conclusions.

**Low severity — clarify the sampling law.** In paper/twobeam.tex:14,58, make the coefficient draw independent of the direction, or require its conditional distribution given \(q\) to be atomless for almost every \(q\). Atomless marginals alone would allow a joint law concentrated on a graph with singleton sections. An explicit sampling assumption resolves the ambiguity. The probability-one conclusion remains specific to each fixed object or prescribed countable collection.

**Two directions.** The distant phase graphs and distinct-frequency mean-square argument give a nonzero analytic minor. Countably many rational-ball chains cover the requisite paired continuations. On each chain the minor's zero set has σ-finite hypersurface measure, so only countably many disjoint level patches have positive measure (twobeam.tex:18–36). At a single exposed wall the two other fields continue the pair through the patch. At multiple walls the affine relation forces the third zero. Truncation and the collar volume then rule out every hidden component (twobeam.tex:43–55, waves.tex:32,65–69). The finite-fiber argument supplies the finite exceptional directions (fibers.tex:21–37). This leaves the original single-plane-wave question open because zero can be exceptional.

**Interval coordinates.** The transfer estimates in strip.tex:117–138 give contraction factor \(5/16\) on each common strip, with at most \(1+32M^2\) strips. This yields the claimed uniform inverse estimate. The energy identity passes to Hilbert–Schmidt limits by trace-norm convergence of the squares. It supplies the positive lower bound needed for closedness. In the derivative, single-integral blocks are small by the near-diagonal majorant, while the double-integral block tends to zero by dominated convergence in four variables. Finite forward substitution and the analytic inverse theorem establish openness and a global analytic inverse (coordinates.tex:33–74).

I reviewed the pinned mathematical arguments and their supplied dependencies. I did not independently check external references or edit files.
