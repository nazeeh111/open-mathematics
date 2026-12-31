# Hadwiger–Nelson · How large must a counterexample be?

**Six colours suffice for every set of at most 11,160 points in the plane.** They also suffice for any graph with at most **315,528 unit edges**, regardless of its vertex count. Each edge joins two points exactly one unit apart.

[Read the paper](unit-circles.pdf) · [Check the vertex bound](points.md) · [Check the edge bound](star.md) · [Run the certificates](#reproduce-the-calculations) · [Source audit](audit.md)

![A vertex and one neighbour share colour 1. Changing the vertex to colour 4 removes the conflict and preserves all nine unit edges.](repair.png)

A single change is easy when a neighbour colour is missing. The challenge is to count how many vertices can change **at the same time** without creating new conflicts. The [edge proof](star.md) identifies a region where that is safe. The [vertex proof](points.md) also uses the directions to neighbouring vertices to decide where to place the colour boundary.

## What this means for the plane

A graph forcing seven colours must have **at least 11,161 vertices and 315,529 edges**. Both conditions are necessary. The exact chromatic number remains open between six and seven. A complete solution would need a colouring valid at every point or an obstruction to all six-colourings.

| Six colours guaranteed through | Earlier bound | This work | Separate replay |
|---|---:|---:|---|
| Points | 10,689 | [11,160](points.md) | [133,184 boxes](checks/point-audit.mjs) |
| Unit edges | 245,510 | [315,528](star.md) | [482,114 cases](checks/star-audit.mjs) |

The comparison is with [O'Neill, Kirkby, Astra and Fable](https://charlesponeill.com/maths-releases/hadwiger-nelson/). The vertex argument uses [Hungerländer's crossing inequality](https://arxiv.org/abs/2612.44886). The two new bounds are computer-assisted mathematical proofs with independent arithmetic checks inside this project. They have not been fully formalized in Lean or externally refereed.

**Explore the geometry.** [Download the self-contained explorer](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/hadwiger-nelson/circles.html) and open it locally. Move two unit circles together and follow a segment as its ends slide around them. The threshold concerns open neighbourhoods of the circles. [HTML source](circles.html) · [TeX source](unit-circles.tex)

## Further results

| Question | Result |
|---|---|
| Where must colour boundaries meet? | In the equivalent [open-patch model](regular.md), some point in at least four closures [shares two labels with a whole arc of its unit circle](necessity.md). |
| When are two unit circumferences an obstruction? | A three-colourable neighbourhood exists exactly outside the separation interval $[d_0,\\sqrt7]$, with [left endpoint](small.md) about 0.63011922. |
| Which agreement laws are impossible? | [The spectrum theorem](spectrum.md) excludes the specified class of Bessel mixtures with finite moments of order greater than one, allowing a jump at the origin. |
| How strong is the local proportion test? | [The optimal coefficient](proportions.md) is $5/3$. [Integer enclosures](checks/compass.json) reject the proposed Bessel-plus-bump law. |
| Can a nearly proper wave be repaired everywhere? | A [sharp cost bound](wave.md), [188-step walk](walk.md) and [sparse row obstruction](cores.md) exclude the indicated families. Other six-colourings remain possible. |

### The geometric argument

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
| `basic` | Integer and rational checks of proportions, frequency band, two-circle sectors, angular words, wave, path and propagation |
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

[Proportions](lean/Proportions.lean) proves the proposed and optimal inequalities, [PathCut](lean/PathCut.lean) the scalar step of a translated test, [Slots](lean/Slots.lean) the forced unit collision in a restricted real rectangle, and [Patches](lean/Patches.lean) the pointwise completion, straddling and diameter assertions. [Acceptance](lean/Acceptance.lean) restates interfaces and prints theorem dependencies. These are partial formal results.

### Discovery programs

[The radial search](search/duel.py) uses NumPy and SciPy. It alternates a finite frequency optimisation with separation by probability kernels, integer colour profiles and [translated inequalities](search/pathcuts.py). [Its trace](search/duel.json) records surviving numerical points of the relaxation. They need not be agreement laws. [The wave generator](search/wave.py) proposes rational wall data for the exact checker.

[The finite graph search](search/graph.py) enumerates word balls in a four-coordinate lattice. A tuple represents $((a+b\sqrt{3L})/D,(c\sqrt3+d\sqrt L)/D)$. The squared unit equation reduces to two integer checks. Approximate coordinates only propose labels for local repair. The words are bytes in lexicographic lattice order compressed with gzip.

| Instance | Vertices | Unit edges | Outcome |
|---|---:|---:|---|
| [Root 11](checks/root11.json), $D=12$, order 7 | 168,307 | 2,070,630 | [Six-colouring](checks/root11.bin.gz) |
| [Root 5](checks/root5.json), $D=42$, order 3 | 396,157 | 4,019,634 | [Six-colouring](checks/root5.bin.gz) |

These particular graphs have many more edges than the uniform threshold. Their certificates do not extend to arbitrary graphs of the same size.
