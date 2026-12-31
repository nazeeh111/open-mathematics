**Review ID** `9afe31a01af536337cdff89a85399b23d0797866059380976357ecf129201fdb`

**Inputs** `BRIEF.md`, `paper/disks.tex`, `paper/electrodes.tex` from the pinned review. No edits.

The intended result is a two-sided resolution scale for distinguishing a pair of equal disks from the best single disk, including unknown position, size and contrast of the rival. Six scalar readings suffice above the noise floor. An explicit admissible single disk defeats even adaptive full-voltage measurements below it. The CEM transfer preserves the scale for fine electrodes at fixed localization. With variable contrast, an exact finite-array ambiguity survives any fixed finite number of polynomial moments.

**One consequential ambiguity, minor repair.** In `paper/electrodes.tex`, the opening geometry and first variance estimate in Theorem “Finite power measurements” need arc cells and localized electrodes. Length alone does not imply the diameter bound used there. Under the usual arc convention the proof works.

To discriminate between interpretations, partition a semicircle into short arcs \(A_l\) and take \(C_l=E_l=A_l\cup(-A_l)\) with each antipodal pair wired as one electrode. These sets satisfy the stated length and coverage conditions if disconnected sets are allowed. Every background potential is even under \(x\mapsto-x\). Coercivity, the trace bound and interior harmonic estimates give \(\nabla u=O(|x|)\) uniformly for all unit drives. At \(z=0,\ q=1,\ h=2a\), the compressed response operator is bounded by \(qI\), so the pair and \(S_*\) differ by at most \(O(a^4)\) for all drives. The claimed scale is of order \(a^2\). Even if electrodes must be arcs, taking \(E_l=A_l\) in those disconnected cells leaves an entire semicircle inaccessible. Explicitly specifying that both \(C_l\) and \(E_l\) are arcs resolves the issue.

**Independent checks on the disk theorem.** The lower estimate correctly handles all rivals. The reflected half-plane trial controls the perpendicular field even near contact. The displaced single disk has scalar dipole response by conformal pullback, and its mixed entries control the center displacement. The numerical factor \(1.18\) in the quadrupole estimate has slack.

An explicit lower constant follows directly. Write \(D=K+H\). The two separation regimes yield \(\|D\|\le2a^2/h^2\). From \((I+2pD)^{-1}\ge I-2pD\) and \(\|\nabla u_3\|_P^2\le3a^2h^2\), the quadrupole error in the lower bound is at most \(24p^2a^4\le3B/32\). Consequently
\[
1.28A\le(2+1.18/256)\Delta+3B/32,\qquad B\le8\Delta/3.
\]
Thus \(A+B<4.5\Delta\), and polarization and current scaling allow \(c_0=1/90\).

For the upper estimate, \(C_0=150\) suffices. On radius \(r\le1/8\), the coefficient bound \(|c_l|\le l\sqrt\delta\) gives the power-density series majorant \((\delta/\pi)(1-r)^{-4}\). Its tail after degree one is bounded by \(14r^2\delta/\pi\). Matching area and first moments costs at most \(140\delta A\). In the bounded-inverse regimes, the interaction and single-disk errors together cost at most \((64+1/8)\delta B\). In the remaining regime both positive powers are bounded by the concentric radius-\(3a\) power, at most \(18p\delta a^2/(1-9a^2)<150\delta B\). Self-adjointness gives the full operator bound. These estimates verify uniformity without assuming a bounded inverse at high contrast near contact.

**CEM and topology.** With the arc clarification, the relative form sandwich handles near contact, and the smaller \(O(\tau|E|)\) perturbation preserves the small-separation cancellation elsewhere. The contact assumptions and fixed localization matter. The exact topology construction is sound. The insulating arc excludes polynomial dependencies by reflection, complexification gives independence of the products, and a finite-dimensional contraction corrects the full nonlinear matrix and moments. The shrinking bridge needs only strong energy convergence. Positivity follows from compact correction supports. The claim correctly allows variable profiles, fixes the array first, and excludes a discrete exceptional set of amplitudes. No additional consequential divergence found.
