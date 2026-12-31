# What is proved and what to check

A single experiment may return one number or an entire function. Count both the physical controls and the information in the reply. Fix the allowed error before deciding whether two explanations can be distinguished.

## One wave

[The focused paper](../paper/schiffer.pdf) uses one positive wavenumber, one fixed unit incident direction and the full complex angular pattern with the spatial origin known. The wall is sound-soft, so pressure vanishes there. The exterior is connected and the bounded open obstacle lies locally on one side of a C² boundary.

| Question | Proposed mathematical answer | Proof source |
|---|---|---|
| Can a ball of arbitrary size share a pattern with some other shape? | No. In a specified frame the degree coefficients have a bound with two factorials in the denominator exactly for a ball centered there. | [Complex zero curves](../paper/rigidity.tex) |
| Do unequal axes work? | Yes, in the angular basis of the corresponding confocal family. There is no size, axis ratio or orientation restriction. The rival need not be an ellipsoid. | [Plane](../paper/ellipse.tex) · [Space](../paper/ellipsoid.tex) |
| How does one find the correct frame? | Complex angular growth recovers the center and the differences of the squared semiaxes. The unique radial Dirichlet level fixes the remaining scalar. | [Growth and extraction](../paper/focal.tex) |
| Can a reference wall be deformed? | Sufficiently small perturbations in specified complex neighborhoods of planar ellipses and spatial balls remain identifiable against connected rivals. The widths are qualitative. | [Planar deformations](../paper/ellipsenear.tex) · [Spatial deformations](../paper/ballneighborhood.tex) |
| What works for each fixed object? | One rule follows nonzero paths from infinity and fills the unreachable region. Its failures occur at finitely many frequencies per compact positive interval for each fixed direction. It can return the larger of several compatible objects. | [Recovery and exceptions](../paper/outer.tex) |
| Is every pair distinguished at a prescribed frequency? | **Unresolved.** A distinct connected collision must be strictly nested or have exposed transverse crossings at rational angles. | [Contact argument](../paper/contact.tex) · [Remaining question](../paper/conclusion.tex) |

The sector argument continues the total field and the function that agrees with its conjugate on real points. On a curve of common zeros the two large-radius bounds together control the complex axial coordinate. A maximum principle excludes a real ray of radial parameters. Taking the supremum of a bounded holomorphic modulus over projected fibers then forces the radius to be constant. For triaxial ellipsoids the separated radial variable has singularities. The projection of an auxiliary plane wave supplies a mathematical solution used to check continuation around them. It does not require a second observation.

The [rational polynomial check](../proofs/separation.py) covers the angular commutators, characteristic restriction, radial normal form and cubic translation. The [independent size sweep](../proofs/equator.py) uses real-variable enclosures for a separate bounded range of the disk and ball result. Both are narrower than a machine verification of the proofs. [The numerical study](../benchmarks/ellipses.json) uses finite data and an ellipse prior. Extending measured angular series far beyond the real circle is unstable.

## Changing an experiment

- [Measuring a frequency derivative](../paper/waves.tex) separates every exact collision to first order. A single additional quadrature can distinguish all candidates for a given exact pattern under the stated generic choice. [The current constructed with that derivative](../paper/transport.tex) traces the exterior up to a null set.
- [Using one coherent mixture](../paper/twobeam.tex) identifies each fixed object for all except finitely many second directions and at most countably many coefficients for each remaining direction. The coefficient zero can be exceptional.
- [Moving a known probe](../paper/bead.tex) uses one backscatter intensity channel and arbitrarily small exterior perturbations. The exact continuum theorem uses a family of measurements. The [simulation](../benchmarks/probe.json) uses a particular pair of translated disks whose unmodified intensities agree.
- [A shape-generic theorem](../paper/generic.tex) treats all positive frequencies and directions simultaneously. A residual set is a category statement. The [random deformation result](../paper/random.tex) instead changes the object by a known small deformation.

## Electrical measurements

The [two-terminal paper](../paper/contact-scan.pdf) uses one scalar power at a time. The continuum strip result needs exact measurements at densely many endpoint pairs. Its last step for the planar conductivity invokes a cited local Calderón preprint. In a separate finite network the optimal count is n(n−1)/2, including baseline. Reconstructing the site matrix cannot identify all possible interior circuits. The one-height and two-height distinction concerns uniform stability under varying contact and physical length per label. The [explicit example](../proofs/mask.py) uses a normalized error of 0.001 and two specified alternatives.

The [one-current paper](../paper/one-current.pdf) assumes known constant conductivity, no contact impedance, known perimeter and physical arclength labels. It establishes sharp minimax area rates and a worst-case area interval in a stated range without a common smoothness bound. [The numerical solver](../inverse_physics/wall.py) implements a local iteration. It is separate from the minimum-distance construction in the proof.

The [one-versus-two resolution result](../paper/sharp.tex) compares round inclusions with full boundary power measurements for a centered pair in the unit tank. With fixed positive polarization p and small common radius a, optimizing both the pair spacing and the single-disk rival gives the asymptotic gap √(6√3) p^(3/2) a³. Changing the shape class, the contact model or the noise norm changes the problem. With a fixed finite array and an electrode gap, [two convex pieces and a disk](../paper/allcontrast.tex) can agree exactly at known contrast.

## Verification status

The [full manuscript](../paper/inverse-physics.pdf) and [reproduction guide](reproduce.md) distinguish estimates, exact arithmetic, independent numerical comparisons and replay of real measurements. The [review log](../review/dispositions.md) records bounded AI checks and revisions. This project has no external referee report. No claim of an exhaustive priority search, journal acceptance or formalization of the full PDE arguments is made.
