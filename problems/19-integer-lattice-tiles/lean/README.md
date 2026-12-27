# Lean verification of the integer lattice gap

The main results in [SurfaceRatio.lean](SurfaceRatio.lean) use real Euclidean space, Lebesgue volume and Hausdorff measure from mathlib. They are in the namespace `IntegerLatticeTiles`. The [downstream checks](Acceptance.lean) restate the question independently of the proof strategy.

| Theorem | What it proves |
|---|---|
| `novagaSong_negative` | The negation of [Question 15 in v2](https://arxiv.org/pdf/2611.34898v2#page=20), called [Question 16 in v1](https://arxiv.org/pdf/2611.34898v1#page=20). |
| `no_equal_volume_balls` | The same impossibility with arbitrary centres and radii subject only to volume equality. The statement writes out the two Hausdorff measures and the convergence to $\sqrt 2$. |
| `integer_tile_gap` | Every sequence of convex integer tiles satisfies the uniform lower bound in Theorem 1. The proof supplies the ball of volume one in each dimension. |
| `surface_area_gap` | The integral bound for every choice of positive radii giving centred equal-volume balls. |
| `comparisonBall_spec` | The chosen ball and tile have equal volume, and both real surface areas are positive. |

## Meaning of the statements

[Target.lean](Target.lean) uses dimension $k+1$ for $k=0,1,\ldots$. A tile is compact and convex with nonempty interior. Its translates by all vectors with integer coordinates cover the entire space and have pairwise disjoint interiors. There is no symmetry, regularity, upper area or choice-of-facets hypothesis.

The numerator is the real value of the $k$-dimensional Hausdorff measure of the frontier. The denominator uses the same measure on the frontier of a closed Euclidean ball. `tile_boundary_finite` and `Sphere.boundary_finite` exclude infinite measures. The argument for `tile_surfaceArea_pos` integrates a coordinate derivative over the tile. A null boundary would make the boundary integral zero, although the volume is one. `normalizedArea_ball_pos` and `ball_recenter` treat the denominator. [AreaScale.lean](AreaScale.lean) proves that the factor converting mathlib's Hausdorff measure to Euclidean area is strictly positive and cancels from the quotient.

The lower limit in the paper means that for every real $w<\sqrt{2+4I}$ the ratio is eventually at least $w$. This formulation includes sequences with unbounded ratios. The proof produces one $I$ for all sequences, with $I>0$ and

$$
\lim_{R\to\infty}\int_0^R -\log q\!\left(\frac{v}{1+r}\right) \,dr=I,
\qquad v=\frac{1}{2\pi e}.
$$

Here `entropyScale` is $v$, `intervalMass` integrates the normal density over $[-1/2,1/2)$, `loss` takes its negative logarithm, and `gain` denotes the finite interval integral. They are defined in [RenyiMass](RenyiMass.lean), [Posterior](Posterior.lean), [Pointwise](Pointwise.lean) and [HeatProfile](HeatProfile.lean), respectively. The endpoints have zero Lebesgue measure. The [numerical enclosure](../enclose.py) is separate from the proof of the strict gap.

## Reproduce the check

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and specifies its dependencies. With elan and Python 3 installed, run from this directory

```sh
lake exe cache get
sh check.sh
```

The [driver](verify.py) uses only the Python standard library. It checks [the source manifest](sources.sha256), resolves the import graph of `Acceptance`, and compiles all local modules with one worker and warnings treated as errors. A new directory under `.lake/` comes first on the import path. The driver rejects an existing output for a module, verifies the source again when compilation finishes and checks the complete input list before and after replay. The object digests must also match at the end.

[Replay.lean](Replay.lean) reads the compiled import graph, rejects local logical axioms and starts from every safe local declaration. It follows the constants in types and bodies and the families of inductive types. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Compiler-generated partial or unsafe implementations cannot supply logical dependencies. Each [requested root](roots.txt) has to be a local theorem.

Replay starts in an empty kernel environment. Lean rechecks the selected project and library declarations in module order. Between modules it retains the verified kernel state and resets the elaborator's per-module name index. Finally it checks the presence of every dependency and each named theorem. This is a second check by Lean's own kernel. It includes library declarations needed for the proofs and omits unrelated library declarations.

[Build, axiom and replay log](axioms.txt) · [Checked inputs](sources.sha256)

The recorded run compiled 40 local modules. The import scan found 955 logical entries. Two generated equation lemmas, `normalizedArea.eq_1` and `surfaceArea.eq_1`, occur with identical types and proofs in both [FlatCuts](FlatCuts.lean) and [BallGeometry](BallGeometry.lean). The replay counts each name once. The empty-environment replay checked 953 distinct local and 45,106 library declarations, 46,059 in all. All 59 theorem checks passed. The four principal results each used exactly the three standard axioms. The run used `sh check.sh` through Lake with the pinned mathlib dependencies already built.

## Proof map

| Step | Where to look |
|---|---|
| Integer fundamental domain, unit volume and Gaussian mass bound at every centre | [TileDomain](TileDomain.lean), [GaussianMass](GaussianMass.lean), [GaussianFactorization](GaussianFactorization.lean) |
| Posterior comparison, strict loss and averaged information penalty | [Pointwise](Pointwise.lean), [PositiveLoss](PositiveLoss.lean), [AveragedPenalty](AveragedPenalty.lean) |
| Heat equation and integration by parts | [SpatialDeriv](SpatialDeriv.lean), [Translation](Translation.lean), [VarianceDeriv](VarianceDeriv.lean), [TiltDerivative](TiltDerivative.lean), [ScoreIdentity](ScoreIdentity.lean), [Averaging](Averaging.lean) |
| Rényi estimate and lower tail of the information | [AveragedPenalty](AveragedPenalty.lean), [InformationTail](InformationTail.lean) |
| Finitely many touching translates, projection formula and the divergence identity on slices | [TileInterfaces](TileInterfaces.lean), [ObliquePrism](ObliquePrism.lean), [FlatCuts](FlatCuts.lean), [FaceIntegration](FaceIntegration.lean) |
| Change of side, Gaussian boundary measure, energy and flux | [InterfaceIntegrals](InterfaceIntegrals.lean), [FlowTests](FlowTests.lean), [FluxEstimates](FluxEstimates.lean), [InterfaceBounds](InterfaceBounds.lean) |
| Uniform control over a fixed variance interval and passage to arbitrarily small variances | [TimeAverage](TimeAverage.lean), [FlowLimits](FlowLimits.lean) |
| Area of the comparison ball and the final ratio | [BallGeometry](BallGeometry.lean), [SurfaceRatio](SurfaceRatio.lean) |

The proof uses the direct comparison in Section 5. Section 4 gives another argument using the perimeter comparison of Novaga and Song. That external comparison is absent from the formal proof. The earlier elementary scalar lemmas in [EntropyGap](EntropyGap.lean) and [BallLimit](BallLimit.lean) remain as independent checks.
