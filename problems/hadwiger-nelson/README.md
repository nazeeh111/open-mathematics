# Seven colours in the Euclidean plane

[Paper](seven.pdf) · [LaTeX source](seven.tex) · [Source archive](seven-source.zip) · [Interactive figure](orbit.html) · [Lean proof and verification](formal/) · [Sources](audit.md)

**Theorem (OpenAI, 9 December 2026).** The chromatic number of the Euclidean plane is seven. For every function $c:\mathbb R^2\to\{1,\ldots,6\}$ there are $x,y$ with $\|x-y\|_2=1$ and $c(x)=c(y)$. The theorem covers arbitrary colour classes. There is a Borel seven-colouring.

The [original article](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/paper.pdf) and [complete Lean proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Erdos508.lean) are by OpenAI. The [unrestricted lower bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Main.lean) combines a transfer theorem with the impossibility of a stationary probability law on certain colour covers. One case of the obstruction uses winding about two holes. The other produces an infinite orbit of directed edges on a triangulated surface.

## Seven colours in the plane and a classification of the auxiliary orbits

The geometric argument would produce an infinite orbit. We determine exactly which orbits the local rules allow. Suppose two permutations $r,s$ satisfy

$$
 r^{10}=s^2=(rs)^3=1,\qquad
 \forall x\quad (r^5x=x\ \text{or}\ r^5sx=sx).
$$

There are **32 transitive actions up to isomorphism, of 22 sizes**. The largest is unique. It has 420 directed edges, also called darts. To construct it, truncate a dodecahedron and join the centre of each decagon to its ten corners. Turn about a vertex by $r$ and reverse the edge by $s$.

The key step is to perform the same moves on an icosahedron. Just six surfaces with a projection to the icosahedron can occur, allowing a rotation of the base. Every action is a quotient of one of them. This gives the [classification](seven.pdf#page=13) and sharp vertex diameters of six edges and 62 in the weighted metric. The latter counts an edge through a centre with weight 11 and any other edge with weight 6. Both the 84-dart and the 420-dart actions reach 62.

The [interactive figure](orbit.html) follows individual edges and compares two shortest paths across the sphere. Download it and open it locally. These darts belong to the auxiliary surface. The question of the least order of a seven-chromatic unit-distance graph is separate.

| Result | Proof or check |
|---|---|
| Every orbit is finite by a preliminary weighted bound of 290 | [Discrete curvature](lean/DiscreteCurvature.lean), adapted from [OpenAI](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/DiscreteCurvature.lean) |
| Euler inequality and 420 bound, allowing shorter periods | [Counting argument](lean/Darts.lean) |
| Every orbit size divides $60k$ for some $1\le k\le7$ | [Simultaneous action on an icosahedron](lean/Sheets.lean) |
| [All 22 orbit sizes](seven.pdf#page=9), including necessity | [Lean classification](lean/Classification.lean), [examples](lean/Examples.lean), [arithmetic](checks/sizes.py) |
| [32 actions and sharp diameters](seven.pdf#page=13) | [Subgroup enumeration](checks/census.py), [independent check by pair identification](checks/census-audit.mjs), [tables](checks/census.json) |
| Connected example on 420 elements | [Lean certificate](lean/Sharp.lean), [construction](checks/orbit.py) |
| Seven colours on every real coordinate pair | [Triangular lattice](lean/Triangular.lean) |
| A finite induced obstruction follows from the unrestricted lower bound | [Ultrafilter proof](lean/FiniteWitness.lean) |
| 29 propositional checks from the ribbon argument | [Proofs](formal/independent/ribbon-proofs.zip), [Python](formal/independent/verify_ribbon.py) and [C++](formal/independent/rup.cpp) checkers |

The [paper’s verification script](formal/paper-replay.txt) reproduced all recorded outputs. The [verification notes](formal/) distinguish this computation from the Lean builds. The [Lean acceptance file](lean/Acceptance.lean) checks the size classification in both directions. The finer classification up to isomorphism is proved in Section 7 of the paper.

## Six-colourings of unit-distance graphs in the plane

[Preprint](unit-circles.pdf) · [LaTeX source](unit-circles.tex) · [Source archive](unit-circles-source.zip) · [Interactive figures](circles.html)

By compactness a finite unit-distance graph requiring seven colours exists. We prove it must have **at least 11,161 vertices and 315,529 edges**. We do not give coordinates for an obstruction.

The edge estimate uses simultaneous recolourings of a randomly placed periodic pattern. The vertex estimate relates the crossing number to the directions of incident edges. We also classify three-colourability of neighbourhoods of two unit circles. The boundary result below is a conditional lemma proved independently of the global impossibility theorem.

| Theorem | Statement | Proof |
|---|---|---|
| A | Six-colourability if there are at most 11,160 vertices or at most 315,528 edges. | [Periodic pattern](wave.md), [edge bound](star.md), [vertex bound](points.md) |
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

The fourfold point alone gives no contradiction. OpenAI’s proof uses additional information on the unit circles of the exceptional points and the global topology of the resulting map.

## Reproduce the calculations

Run from this directory with Python 3.10 or later, Node.js 20 or later, and a C++17 compiler supporting 128-bit integers. The checks use no downloaded packages. The large graph checks need several hundred megabytes of memory. The following runs all four groups.

~~~sh
python3 -B checks/run.py
~~~

For a subset use one or more group names after the script name.

| Group | Scope |
|---|---|
| `basic` | Integer and rational checks of proportions, frequency band, two-circle sectors, angular words, wave, path, propagation, residue classes the 32 auxiliary actions and the algebraic marginal tests |
| `graphs` | Rebuild exact unit incidences and verify the two compressed colour assignments |
| `moving` | Compile the C++ interval checker, recompute the wave data, and check the edge and vertex bounds |
| `javascript` | Test the interactive figures and independently replay both finite bounds and the orbit classification |

[The star checker](checks/stars.py) takes a compiled copy of [moving.cpp](checks/moving.cpp). It recomputes the angular histogram from the wall data. The [JavaScript replay](checks/star-audit.mjs) evaluates the knots at high precision as a consistency check, accumulates signed angular differences and directly evaluates all three branches. The proof of the outward rounding belongs to the primary checker. The [vertex checker](checks/points.py) uses [a second C++ calculation](checks/tilt.cpp). Its [independent replay](checks/point-audit.mjs) locates minima by cumulative derivatives and binary search. The visualization test checks the embedded geometry functions.

### Lean 4

The [Lean project](lean/lakefile.toml) uses Lean and Mathlib 4.19.0. With the dependencies available, run

~~~sh
cd lean
lake build
lake env lean Acceptance.lean
~~~

[Proportions](lean/Proportions.lean) proves the proposed and optimal inequalities, [PathCut](lean/PathCut.lean) the scalar step of a translated test, [Slots](lean/Slots.lean) the forced unit collision in a restricted real rectangle, [Patches](lean/Patches.lean) the pointwise completion, straddling and diameter assertions, and [Residue](lean/Residue.lean) the five-colour rules for two infinite sets of points and a sufficient congruence condition. [Acceptance](lean/Acceptance.lean) restates interfaces and prints theorem dependencies. These results formalize parts of the second paper. For the first paper, [the necessity and sufficiency proof](lean/Classification.lean) includes arbitrary ambient sets, shorter periods and repeated positions. The [transcript](formal/local-lean.txt) records the dependencies.

## Search programs

[Finite marginal tests](marginals.md) turn the unrestricted obstruction into a complete sequence of finite tests on algebraic points. A single finite set forces $m\,p(1)\ge1$, where $m$ counts its unit edges. The [exact enumeration](search/algebraic.py) searches by polynomial degree, coefficient size, denominator and path length. There is no practical stopping bound. The [small tests](checks/algebraic_test.py) include a Moser spindle in a 451-vertex graph.

[The radial search](search/duel.py) uses NumPy and SciPy. It alternates a finite frequency optimisation with separation by probability kernels, integer colour profiles and [translated inequalities](search/pathcuts.py). [Its trace](search/duel.json) records surviving numerical points of the relaxation. They need not be agreement laws. [The wave generator](search/wave.py) proposes rational wall data for the exact checker.

[The finite graph search](search/graph.py) enumerates word balls in a four-coordinate lattice. A tuple represents $((a+b\sqrt{3L})/D,(c\sqrt3+d\sqrt L)/D)$. The squared unit equation reduces to two integer checks. Approximate coordinates only propose labels for local repair. The words are bytes in lexicographic lattice order compressed with gzip.

| Instance | Vertices | Unit edges | Outcome |
|---|---:|---:|---|
| [Root 11](checks/root11.json), $D=12$, order 7 | 168,307 | 2,070,630 | [Six-colouring](checks/root11.bin.gz) |
| [Root 5](checks/root5.json), $D=42$, order 3 | 396,157 | 4,019,634 | [Six-colouring](checks/root5.bin.gz) |

Both graphs admit a common [five-colouring of their ambient lattices](residue.md). The original six-colour assignments are retained as test inputs. For mixed directions the same note gives a six-colouring under a hypothesis on the allowed unit vectors. It also explains how a finite quotient can need eight colours even when the original graph needs at most seven.
