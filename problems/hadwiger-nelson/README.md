# Seven colours in the Euclidean plane

[Paper](seven.pdf) · [LaTeX source](seven.tex) · [Source archive](seven-source.zip) · [Interactive figure](orbit.html) · [Lean proof and verification](formal/) · [Sources](audit.md)

**Theorem (OpenAI, 9 December 2026).** The chromatic number of the Euclidean plane is seven. For every function $c:\mathbb R^2\to\{1,\ldots,6\}$ there are $x,y$ with $\|x-y\|_2=1$ and $c(x)=c(y)$. The theorem covers arbitrary colour classes. There is a Borel seven-colouring.

The [original article](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/paper.pdf) and [complete Lean proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Erdos508.lean) are by OpenAI. The [unrestricted lower bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Main.lean) combines a transfer theorem with the impossibility of a stationary probability law on certain colour covers. One case uses winding about two holes. In the other case, a hypothetical colouring would force an infinite orbit of directed edges on a triangulated surface.

## From two points to the constructible plane

[Paper](compass/compass.pdf) · [Proof and certificate](compass/) · [Lean theorem](compass/CircleSeven.lean)

Start with opposite corners of a unit square. At each round add every intersection of unit circles centred at distinct known points. Include all unit edges. [Lean checks](compass/verification.txt) that these finite graphs eventually have chromatic number seven, using OpenAI's obstruction and a change of field due to [Sergi Galán](https://github.com/decalion89/chromatic-number-of-the-plane/blob/cb660f322dce47a773f347d39818ffc46e6ca72c/notes/six_over_fields.md). The first such round remains unknown.

The sixth round is the first that needs at least four colours. Round five admits a [certified three-colouring](compass/fifth.py). Yet any random three-labelling of the same set that gives equal agreement probabilities at equal distances has $p(1)\ge1/16$. This illustrates how a joint probability test can detect a conflict before the graph itself does.

## Classification of the auxiliary orbits

In the second case let $r$ turn a directed edge about its first vertex and let $s$ reverse it. The local rules are

$$
 r^{10}=s^2=(rs)^3=1,\qquad
 \forall x\quad (r^5x=x\ \text{or}\ r^5sx=sx).
$$

**Up to isomorphism there are 32 transitive actions of 22 sizes.** The [proof](seven.pdf#page=4) first follows the two moves simultaneously on an icosahedron. This removes possible degeneracies. Measure a full turn in 420 units. Assign angles $(70,70,70)$ to ordinary triangles and $(40,85,85)$ to the others, placing 40 at the vertex of degree ten. Each vertex falls short of a full turn by at least two units per outgoing edge. The total deficit on the sphere is 840, so there are at most 420 directed edges.

The largest example is unique. Truncate a dodecahedron and join the centre of each decagon to all ten corners. In the [interactive figure](orbit.html), reverse an edge to see how the two deficits balance. Then compare paths between opposite centres. Six edges suffice, but a path of seven edges reduces the cost from 66 to 62 when edges touching a centre cost 11 and the others cost 6. Open either interactive figure locally in a browser.

* [Dutour and Deza, Theorem 6.3 and Figure 30](https://mathieudutsik.github.io/Publications/FaceRegular.pdf), already list the dual polyhedra. We recover their [six maps](seven.pdf#page=8) directly, classify the [32 quotients](seven.pdf#page=11) allowing shorter periods, and prove the [sharp diameters](seven.pdf#page=12). [Python](checks/census.py) and [JavaScript](checks/census-audit.mjs) check the [tables](checks/census.json) by different methods.
* Lean 4.19 checks [exactly which sizes occur](lean/Classification.lean) and the [420-element example](lean/Sharp.lean). The isomorphism count and sharp diameters are proved on paper. The [formal verification notes](formal/) distinguish these results from the upstream Lean proof and the [29 ribbon certificates](formal/independent/verification.txt).

## Finite graphs and circle geometry

[Second paper](unit-circles.pdf) · [LaTeX](unit-circles.tex) · [Source archive](unit-circles-source.zip) · [Interactive figures](circles.html)

* **Finite bounds.** A seven-chromatic plane unit-distance graph needs at least **11,161 vertices and 315,529 edges**. The [vertex proof](points.md) uses [Hungerländer’s crossing inequality](https://arxiv.org/abs/2612.44886). The [edge proof](star.md) uses simultaneous recolourings of a [periodic pattern](wave.md). Both are computer-assisted, with separate [vertex](checks/point-audit.mjs) and [edge](checks/star-audit.mjs) replays. These are the bounds proved here. The [literature comparison](audit.md#finite-unit-graphs) includes stronger numerical claims from Electric that we have not independently verified. The papers here have not been externally refereed.
* **Two circles.** Two unit circumferences have a three-colourable open neighbourhood exactly when their centres are separated by a distance outside $[d_0,\sqrt7]$, where $d_0=0.6301192196\ldots$. The proofs cover the [lower](small.md) and [upper](bicycle.md) endpoints and the [singular case](tangent.md). The [boundary theorem](necessity.md) is conditional on a six-colour patch system. The global theorem rules out such a system.
* **Local proportions.** In the [24-gon test](proportions.md) the proposed coefficient 2 can be lowered to $5/3$, which is [optimal](lean/Proportions.lean). The Bessel candidate violates even the original inequality by [more than 0.01387637](checks/compass.json). This rejects that candidate. The [spectral estimates](spectrum.md) have additional hypotheses.

## From local colour statistics to a finite graph

[Paper](finite/finite.pdf) · [Construction and checks](finite/)

A contradiction between agreement probabilities on small configurations can be converted into a finite graph. If the comparisons form a tree, one copy of each configuration suffices. [Theorem 2](finite/finite.pdf#page=2) determines when matching the placement distributions around cycles has polynomial or exponential cost.

A [9,190-point example](finite/finite.pdf#page=6) shows why agreement probabilities matter. Its graph needs three colours. Requiring each individual pair and its translates to have the same equal-or-different answer raises the minimum to eight. Both [Python](finite/heptagon.py) and [C++](finite/heptagon.cpp) check the finite calculation.

## Where the search stops

[Compactness](lean/FiniteWitness.lean) guarantees a finite graph requiring seven colours. **We have no explicit coordinates for one.** The 420 directed edges above belong to an auxiliary surface. They give no bound on the size of a finite obstruction.

The [radial search](search/duel.py) tests necessary conditions. Its [surviving spectra](search/duel.json) need not come from jointly distributed labels. [Finite joint tests](marginals.md) are complete using the known obstruction theorem, but give no practical stopping bound. Both large graphs in the [lattice search](search/graph.py) lie in a [five-colourable family](residue.md), so enlarging either search cannot succeed.

The decisive missing input for the [finite construction](finite/) is a rational comparison score with strictly positive summed minimum over all proper six-labellings of manageable configurations. No such score is known here. A certificate would need exact coordinates, verified unit edges and a checkable proof that all six-labellings fail.

## Reproduce the calculations

Run from this directory with Python 3.10+, Node.js 20+ and a C++17 compiler with signed 128-bit integers. These checks run offline. For a subset, append one or more of `basic`, `graphs`, `moving`, `javascript`.

~~~sh
python3 -B checks/run.py
python3 -B checks/archives.py
python3 -B compass/fifth.py --both
python3 -B compass/transfer.py
~~~

[Recorded output](checks/verification.txt) · [Lean builds and proof sources](formal/) · [Source audit](audit.md)

<details>
<summary>Proof guide and search inputs</summary>

For a closed colour support, a connected part of it excludes the same colour at a point if some distances to that part are less than one and others are greater than one. The proof follows changes of colour around circles and tracks how those exclusions propagate.

1. [Three-colour transition graphs](rings.md) give a continuous map to the perimeter of a triangle. [Compactness and regular cuts](interval.md) connect exact distances and intervals for three colours.
2. [The two-circle motion](bicycle.md), [its short-separation regime](small.md), [stability under perturbations](collars.md) and [the case of separation one](tangent.md) control pairs of centres.
3. [At least four closures must meet](multiplicity.md). [Two outside colours cannot cover the circle](binary.md) under the stated multiplicity condition. [Five or more labels](five.md) and [local recolouring](necessity.md) yield the required two-label arc. [Crossings](crossings.md) are the case of two disjoint pairs at a fourfold point.
4. The earlier [map proof](trivalent.md) and [sector enumeration](switches.md) are alternative arguments with extra hypotheses. The main proof does not need those hypotheses.

The fourfold point alone gives no contradiction. OpenAI’s proof uses additional information on the unit circles of the exceptional points and the global topology of the resulting map.

See also the [finite path obstruction](walk.md), [sparse prescribed rows](cores.md) and [translated inequalities](search/pathcuts.py). The [wave generator](search/wave.py) proposes rational inputs. The [algebraic search](search/algebraic.py) has a [451-vertex regression test](checks/algebraic_test.py) containing a Moser spindle.

[The finite graph search](search/graph.py) enumerates word balls in a four-coordinate lattice. A tuple represents $((a+b\sqrt{3L})/D,(c\sqrt3+d\sqrt L)/D)$. The squared unit equation reduces to two integer checks. Approximate coordinates only propose labels for local repair. The words are bytes in lexicographic lattice order compressed with gzip.

| Instance | Vertices | Unit edges | Outcome |
|---|---:|---:|---|
| [Root 11](checks/root11.json), $D=12$, order 7 | 168,307 | 2,070,630 | [Six-colouring](checks/root11.bin.gz) |
| [Root 5](checks/root5.json), $D=42$, order 3 | 396,157 | 4,019,634 | [Six-colouring](checks/root5.bin.gz) |

Both graphs admit a common [five-colouring of their ambient lattices](residue.md). The original six-colour assignments are retained as test inputs. For mixed directions the same note gives a six-colouring under a hypothesis on the allowed unit vectors. It also explains how a finite quotient can need eight colours even when the original graph needs at most seven.

</details>
