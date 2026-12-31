# Six-colourings of unit-distance graphs in the plane

[Preprint (PDF)](unit-circles.pdf) · [LaTeX source](unit-circles.tex) · [Source archive](unit-circles-source.zip) · [Computational verification](#reproduce-the-calculations) · [Lean 4](lean/) · [Literature and dependencies](audit.md)

**Abstract.** Every unit-distance graph in the plane with at most 11,160 vertices or at most 315,528 edges admits a proper six-colouring. The edge bound uses simultaneous recolourings of a randomly placed periodic pattern. The vertex bound uses the relation between a crossing-number estimate and the directions of the incident edges. We also give a necessary condition on colour boundaries in an equivalent open-set formulation of the Hadwiger–Nelson problem.

The exact chromatic number of the Euclidean plane remains open between six and seven. A finite graph forcing seven colours would need at least 11,161 vertices **and** 315,529 edges.

## Results

| Theorem | Statement | Proof |
|---|---|---|
| A | Six-colourability under either finite bound above. | [Periodic pattern](wave.md), [edge bound](star.md), [vertex bound](points.md) |
| B | In every six-colour patch system, some point belongs to at least four colour closures. Two of those labels constitute the full list on an open arc of its unit circle. | [Open-set reduction](regular.md), [fourfold point](multiplicity.md), [circular boundary](necessity.md) |
| C | Two unit circumferences at centre distance $d$ have a three-colourable open neighbourhood exactly when $d$ lies outside $[d_0,\sqrt{7}]$, where $d_0=0.6301192196\ldots$. | [Lower threshold](small.md), [upper threshold](bicycle.md), [stability](collars.md), [separation one](tangent.md) |

For Theorem A the corresponding bounds in [O’Neill, Kirkby, Astra and Fable](https://charlesponeill.com/maths-releases/hadwiger-nelson/) are 10,689 vertices and 245,510 edges. The vertex proof uses [Hungerländer’s crossing inequality](https://arxiv.org/abs/2612.44886). The two new bounds have separate arithmetic replays of [482,114 cases](checks/star-audit.mjs) and [133,184 boxes](checks/point-audit.mjs). The proofs have not been externally refereed. The Lean files cover selected lemmas.

The [interactive figures](circles.html) illustrate the moving unit segment and the tangent-disk test. Open the file locally in a browser. The figures use numerical approximations. The endpoint proofs use exact inequalities.

Further results include a [sharp inequality for local colour proportions](proportions.md), [a spectral tail condition](spectrum.md), a [finite path obstruction](walk.md), a [restriction on sparse prescribed rows](cores.md) and an [arithmetic condition on unit vectors](residue.md). The proposed Bessel mixture fails the [24-gon test](checks/compass.json).

## Structure of the proofs

For a closed colour support, a connected part of it excludes the same colour at a point if some distances to that part are less than one and others are greater than one. The proof follows changes of colour around circles and tracks how those exclusions propagate.

1. [Three-colour transition graphs](rings.md) give a continuous map to the perimeter of a triangle. [Compactness and regular cuts](interval.md) connect exact distances and intervals for three colours.
2. [The two-circle motion](bicycle.md), [its short-separation regime](small.md), [stability under perturbations](collars.md) and [the case of separation one](tangent.md) control pairs of centres.
3. [At least four closures must meet](multiplicity.md). [Two outside colours cannot cover the circle](binary.md) under the stated multiplicity condition. [Five or more labels](five.md) and [local recolouring](necessity.md) yield the required two-label arc. [Crossings](crossings.md) are the case of two disjoint pairs at a fourfold point.
4. The earlier [map proof](trivalent.md) and [sector enumeration](switches.md) are alternative arguments with extra hypotheses. The main proof does not need those hypotheses.

A remaining problem is to exclude, or consistently realise across the plane, the required circular interfaces. The existence of a fourfold point alone gives no contradiction.

## Reproduce the calculations

Run from this directory with Python 3.10 or later, Node.js 20 or later, and a C++17 compiler supporting 128-bit integers. The checks use no downloaded packages. The large graph checks need several hundred megabytes of memory. The following runs all four groups.

~~~sh
python3 -B checks/run.py
~~~

For a subset use one or more group names after the script name.

| Group | Scope |
|---|---|
| `basic` | Integer and rational checks of proportions, frequency band, two-circle sectors, angular words, wave, path, propagation and residue classes |
| `graphs` | Rebuild exact unit incidences and verify the two compressed colour assignments |
| `moving` | Compile the C++ interval checker, recompute the wave data, and check the edge and vertex bounds |
| `javascript` | Test the interactive geometry formulas and independently replay both finite bounds |

[The star checker](checks/stars.py) takes a compiled copy of [moving.cpp](checks/moving.cpp). It recomputes the angular histogram from the wall data. The [JavaScript replay](checks/star-audit.mjs) evaluates the knots at high precision as a consistency check, accumulates signed angular differences and directly evaluates all three branches. The proof of the outward rounding belongs to the primary checker. The [vertex checker](checks/points.py) uses [a second C++ calculation](checks/tilt.cpp). Its [independent replay](checks/point-audit.mjs) locates minima by cumulative derivatives and binary search. The visualization test checks the embedded geometry functions.

### Lean 4

The [Lean project](lean/lakefile.toml) uses Lean and Mathlib 4.19.0. With the dependencies available, run

~~~sh
cd lean
lake build
lake env lean Acceptance.lean
~~~

[Proportions](lean/Proportions.lean) proves the proposed and optimal inequalities, [PathCut](lean/PathCut.lean) the scalar step of a translated test, [Slots](lean/Slots.lean) the forced unit collision in a restricted real rectangle, [Patches](lean/Patches.lean) the pointwise completion, straddling and diameter assertions, and [Residue](lean/Residue.lean) the five-colour rules for two infinite sets of points and a sufficient congruence condition. [Acceptance](lean/Acceptance.lean) restates interfaces and prints theorem dependencies. These are partial formal results.

## Search programs

[The radial search](search/duel.py) uses NumPy and SciPy. It alternates a finite frequency optimisation with separation by probability kernels, integer colour profiles and [translated inequalities](search/pathcuts.py). [Its trace](search/duel.json) records surviving numerical points of the relaxation. They need not be agreement laws. [The wave generator](search/wave.py) proposes rational wall data for the exact checker.

[The finite graph search](search/graph.py) enumerates word balls in a four-coordinate lattice. A tuple represents $((a+b\sqrt{3L})/D,(c\sqrt3+d\sqrt L)/D)$. The squared unit equation reduces to two integer checks. Approximate coordinates only propose labels for local repair. The words are bytes in lexicographic lattice order compressed with gzip.

| Instance | Vertices | Unit edges | Outcome |
|---|---:|---:|---|
| [Root 11](checks/root11.json), $D=12$, order 7 | 168,307 | 2,070,630 | [Six-colouring](checks/root11.bin.gz) |
| [Root 5](checks/root5.json), $D=42$, order 3 | 396,157 | 4,019,634 | [Six-colouring](checks/root5.bin.gz) |

Both graphs admit a common [five-colouring of their ambient lattices](residue.md). The original six-colour assignments are retained as test inputs. For mixed directions the same note gives a six-colouring under a hypothesis on the allowed unit vectors. It also explains how a finite quotient can need eight colours even when the original graph needs at most seven.
