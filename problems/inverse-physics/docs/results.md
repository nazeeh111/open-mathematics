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

## Finite and noisy wave data

The [finite-data paper](../paper/one-tone.pdf) treats a fixed, unknown C² obstacle with connected exterior. It does not require the algorithm to know a bounding box, a curvature bound or the topology. Use one plane wave and take complex readings on a fixed open patch of receiver angles. As resolution m increases the rule uses (2m+1)^(n−1) readings with error at most (m+1)^(−2m). This is a high-precision asymptotic regime.

- **Uniform over compact families.** Fix a compact C² family and a compact positive frequency band. For each object and direction, at most a bounded number of intervals of length O(m^(−β)) must be removed, for some β > 0. Elsewhere a single rule returns a solid containing the true solid. The errors for the solid and wall are both O(m^(−β)) in Hausdorff distance. The deleted intervals depend on the object. [The statement](../paper/tone-intro.tex) · [pressure paths](../paper/tone-paths.tex) · [algorithm](../paper/tone-reader.tex) · [first contact](../paper/tone-verify.tex).
- **At a fixed frequency.** If the exterior nonzero set is connected the estimate holds eventually. For every prescribed k₀ one can instead use k₀ + 1/log(m+1) at stage m, with no frequency randomness and no previous readings. This is a different wave at each precision. No uniform onset over all objects is asserted.
- **One extra number.** If the family has a common size bound, a sufficiently low-frequency modulus at any receiver controls the remaining smaller alternatives. For ordered shapes inside a ball of radius a, any normalized amplitude gap controls every complex gap at the same or lower frequency up to constants if ka ≤ 1/64 in the plane or ka ≤ 1/16 in space. These are sufficient bounds. With uniform geometric control the exponent 2/(n+1) for worst-case shape error on a chain is sharp. [Comparison](../paper/order.tex) · [uniform geometric bounds](../paper/order-stability.tex) · [arithmetic](../proofs/order.py).
- **A reversal.** In three dimensions a connected outer obstacle can have exactly the same backscatter magnitude as a strictly smaller ball when the allowed enclosing radius has ka > π/8. This result concerns a single modulus. [Construction](../paper/order-limit.tex).

The practical [pressure-path program](../inverse_physics/paths.py) uses a fixed image window and much smaller continuation orders. A [development run](../benchmarks/paths.json) exposed leaks. A revised rule was tested on [24 new shapes and a separate disk pair](../benchmarks/buffered.json) with [an independent integral-equation solver](../inverse_physics/layers.py). Mean overlap exceeded 97% at both noise settings on the 24 smooth shapes. Both reconstructions of the separate pair incorrectly joined the disks. These are finite experiments with known error magnitudes. They do not validate the asymptotic constants or certify individual shapes.

## Two switched drives

[The electrical comparison](../paper/two-drives.pdf) assumes a fixed reference, a pointwise conductivity increase supported away from the wall, and the same unknown contacts before and after. Four separate electrode arcs occur in cyclic order. Drive the first and third, then the second and fourth. The inactive arcs are insulated. The sum of the two power drops is comparable to the largest power drop obtainable with any ideal current of unit reference energy. The constants depend on ellipticity, the boundary clearance and the arcs. One preassigned real drive can lose an unbounded factor even in a scalar material.

With matrix eigenvalues in [1/K, K] and a minimum jump λ in every direction, one signed pair achieves the sharp order (ε/λ)^(1/K) for the smallest reliably detectable area over this matrix class. Here ε bounds the error in a measured power difference. Without the minimum jump, fixed-area changes can give arbitrarily small signals. No claim of shape recovery from two powers follows. [Two-point representation](../paper/cross.tex) · [proof of the comparison](../paper/cross-point.tex) · [area and one-drive lower bounds](../paper/cross-area.tex) · [finite element test](../benchmarks/crossed.json).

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
