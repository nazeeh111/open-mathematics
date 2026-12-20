# Exact one-copy LOCC for three ququart states

The [manuscript](../../paper/main.pdf) and [reproduction notes](../../verification.md) use Alice-first amplitudes. The [acceptance module](AcceptanceDirect.lean) gives four ways to use the formal result.

| Theorem | Statement |
| --- | --- |
| `LOCC.amplitudes_discriminated` | For three arbitrary complex amplitude arrays with maximally mixed marginal and pairwise zero inner products, derive normalization and a successful measurement tree with either choice of sender. |
| `LOCC.ququart_discrimination` | The coefficient-matrix version, with a separate probability equation for each true and reported label. |
| `LOCC.Six.both_initiators` | For every orthogonal unitary encoding, construct exact trees in both directions. Every wrong-answer terminal matrix vanishes. |
| `LOCC.Six.ququart_LOCC` | The [original universal target](QuquartTree.lean) at the common outcome budget $4,2,2,3$. The last index is a local answer. |

## Verify

Install Lean 4.19.0 through Elan and Python 3.10 or newer. From this directory run

```sh
lake exe cache get
lake env python3 verify_direct.py
```

The checked-in [manifest](lake-manifest.json) pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records the other dependencies. The first command obtains precompiled dependencies. The [second](verify_direct.py) independently compiles each local module needed for `AcceptanceDirect` in dependency order, with an empty output directory and warnings treated as errors. It uses only the Python standard library. A normal `lake build` is also available.

Each headline theorem and both [domain checks](MeasurementControls.lean) are audited in [AcceptanceDirect](AcceptanceDirect.lean). The [replay program](ReplayDirect.lean) loads their declaration data, follows the logical dependencies, checks the axiom set, then calls `Lean.Environment.replay` on that closure in an empty kernel environment. The replay checks proof terms independently of the original elaboration using the Lean kernel. It processes the files in import order and retains the checked kernel environment across module boundaries. Refreshing the elaborator's name index at each boundary keeps private names from distinct modules separate. The kernel starts empty. Neither the numerical solver nor the finite Python tests contribute data or lemmas to any Lean proof.

## Proof map

The prefixes below are file names. The principal namespaces are `LOCC.QuquartTree`, `LOCC.Six` and `LOCC.Transfer`.

| Topic | Source and role |
| --- | --- |
| State and protocol | [StateInputs](StateInputs.lean) turns an Alice-first tensor into a Bob-by-Alice coefficient matrix and proves its normalization. [Born](Born.lean) states the probability-level predicate `measured`. [QuquartTree](QuquartTree.lean) defines each local instrument and terminal branch. [PhysicalTree](PhysicalTree.lean) sums the squared terminal norms by repeated completeness. [UnitaryReduction](UnitaryReduction.lean) transports witnesses through local unitaries, phases and sender reversal. |
| Basis measurements | [SpectralCut](SpectralCut.lean), [FrameReduction](FrameReduction.lean), [Conjugations](Conjugations.lean) and [OneWay](OneWay.lean) build a simultaneous basis and a physical protocol for the perpendicular-representative case. [BranchTree](BranchTree.lean) builds the binary tree, also handling zero-probability histories. |
| Exterior square | [SixSpace](SixSpace.lean) and [Coordinates](Coordinates.lean) describe real six-space and its coordinate planes. [Exterior](Exterior.lean) proves the skew Clifford identities. [HodgeAction](HodgeAction.lean) derives the real isometry from a four-dimensional Pfaffian calculation. [RelativeSpectrum](RelativeSpectrum.lean) and [Chart](Chart.lean) put every trace-zero relative into an oriented eigenframe. [OneWayGeometry](OneWayGeometry.lean) also covers repeated spectra. |
| Choosing a plane | [SignedTransport](SignedTransport.lean) proves the inverse identities on the signed complement. [SignedPencil](SignedPencil.lean) and [NodeWinding](NodeWinding.lean) choose the determinant sign. [AxisTransfer](AxisTransfer.lean), [Compression](Compression.lean) and [Endpoints](Endpoints.lean) prove the two transfer identities and exclude scalar compressions. [TransferPlane](TransferPlane.lean) and [TransferSpectrum](TransferSpectrum.lean) prove the sign and eigenline alternatives in real coordinates. |
| From a plane to two branches | [ProjectionTrace](ProjectionTrace.lean) proves the orthogonality criterion. [AxisGeometry](AxisGeometry.lean), [RegularAxis](RegularAxis.lean) and [EndpointTransfer](EndpointTransfer.lean) construct the candidate splits, including common eigenvectors. [PhysicalSplit](PhysicalSplit.lean) supplies both complementary frames and the tree. |
| Conditional qubit | [GammaProtocol](GammaProtocol.lean) builds the filter direction. [PhaseLift](PhaseLift.lean), [Bar](Bar.lean) and [Pairwise](Pairwise.lean) manage the phase and conjugation equations. [CliffordTrace](CliffordTrace.lean), [SpinCrossing](SpinCrossing.lean) and [FilterPath](FilterPath.lean) prove the sign conditions, root selection and completeness of the two effects. [Imaginary](Imaginary.lean), [RankProjector](RankProjector.lean), [QubitBasis](QubitBasis.lean) and [FilterContinuation](FilterContinuation.lean) produce the reply basis and orthogonal readout. |
| Assembly | [ExactQuquart](ExactQuquart.lean) combines the alternatives without a density hypothesis. [AcceptanceDirect](AcceptanceDirect.lean) applies the resulting theorem to the original amplitudes. |

## Earlier arguments

The [standard-library examples](../README.md), [compactness result](ClosedSuccess.lean), [Moore cubic](SpinSchur.lean) and [older score calculation](NodeScore.lean) remain available separately. The following historical notes describe their uses.

`SpinSchur.lean` expands the two-by-two quaternionic Schur determinant
for arbitrary real quaternionic entries and identifies it with the
Moore cubic multiplied by its pivot. It also proves that the Moore
cubic vanishes for three arbitrary two-component quaternionic columns
over the reals, by normalizing the resulting coordinate polynomial.

`TreeVariance.lean` proves the finite conditional variance identity in a
real inner-product space. It telescopes the identity on finite
martingale trees with arbitrary finite branching, including prefixes obtained by stopping at arbitrary
nodes. A uniform bound on stopped terminal energies then bounds the
expected sum of squared increments. The LOCC-to-martingale reduction
and the concrete overlap-to-Alice estimate are in the mathematical writeup.
The tree certificate propagates any such edgewise increment bound.

```sh
lake build Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Tactic.Ring
lake env lean TreeVariance.lean
```


`PencilScore.lean` proves the oriented pair cancellation and three-vector energy identity used in the [quartic continuation test](../../pencil-score.md). Run `lake env lean PencilScore.lean` in this directory.
