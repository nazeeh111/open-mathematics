# Flips and the cost of repairing one omission

The [standalone manuscript](../one-omission.tex) contains the proofs and six TikZ figures. All constructions use only the vertices of the polytope. General position means no four vertices are coplanar.

## Results and limitations

* To replace the cell over a facet \(abc\) by a specified new tetrahedron, project the latter from the cone vertex. Exactly the old cells whose projected interiors meet the interior of that polygon must be lost. A sequence of strict geometric flips attains that loss.
* It is possible to make the original cell immune to any two-to-three flip, even after arbitrary changes preserving it, precisely when every three-cycle through the cone vertex and an edge of \(abc\) is facial. This includes every four-connected sphere. In the corresponding realizations deleting the cell loses a whole edge star.
* In five-connected spheres on \(n\ge 33\) vertices, let \(k\) count the corners of the facet off the rim of the projected disk. The sharp worst-case minimum loss is \(\Delta_k\) old cells. For \(k=1,2,3\) these numbers are the floors of \((n-2)/2,(n+2)/3,(2n+16)/9\), respectively. The associated sharp worst-case minimum flip count and deletion radius are \(\Delta_k-2\) and \(\lfloor\Delta_k/2\rfloor\).
* For every \(n\ge64\) examples attaining all three bounds with \(k=3\) have a path missing only this cell. The least repair radius is \(\lfloor(n+8)/9\rfloor\) both for arbitrary fillings with two marks per cell and for a single spanning path in the original cone. Distances are measured in the original dual graph.

The sharp maxima concern deletion without traversal constraints. The path result gives a family of exact radii. It gives no universal upper bound for repairs of prescribed paths. The construction leaves [TOPP 29](https://topp.openproblem.net/p29) open.

## Verify

Use Python 3.10 or newer and the standard library. Run from this directory with assertions enabled. The programs read the source when requested and otherwise compute in memory.

~~~sh
python3 -B check.py --tex ../one-omission.tex
python3 -B rimcheck.py
python3 -B geometry.py 33 37 64 68 69 72
python3 -B owners.py --all
~~~

* **check.py** compares nineteen cap triangles, seven paths and seventeen layer transitions against the manuscript. It checks all local routings and assembles the actual spheres, vertex splits and used edges. The checks include the vertex links, Euler characteristic, short cycles, ownership counts for the base spheres, corner degrees, shortest cycles through the gap, original dual distances, path connectivity, end contacts and precise visit changes. The default parameters are 3, 4, 5, 6, 7, 8, 12 and 20. Each parameter tests nine orders. Each row with a dash has a deletion certificate only.
* **rimcheck.py** constructs the cases with one and two interior corners on every order from 33 through 100. It checks the short-cycle criterion, degrees and radii.
* **geometry.py** takes actual vertex counts, one or more integers at least 33. It realizes the three-interior-corner examples by solving the equilibrium equations, lifting, perturbing to general position and checking strict supporting planes using integers. The modular Vandermonde test certifies all quadruples at once. The program replays deletion by ear flips separately at every corner, checking all strict segment-triangle intersections, count and final loss. Large instances use large integers.
* **owners.py** tests the prescribed replacement rule using two drawings of a fourteen-vertex example. It calculates the required lost set directly by intersection in the plane, completes a plane graph, finds downward diagonal changes and tests all spatial flips after reversal. In each drawing all 190 choices pass. The final flip is two-to-three in 94 cases and three-to-two in 96.

The scripts verify finite examples and certificates. The proofs over arbitrary fillings, the embedding and lifting argument, the degree inequalities, the extensions to all lengths and the lower bounds are in the manuscript.

For a longer combinatorial check, for example, run

~~~sh
python3 -B check.py 9 10 11 14 18
~~~

## Typeset

Use a TeX distribution containing amsart, amsmath, amssymb, booktabs, microtype, TikZ and hyperref. No separate artwork, shell commands from TeX or bibliography files are needed. In the directory containing the source, run

~~~sh
pdflatex -shell-restricted -halt-on-error one-omission.tex
pdflatex -shell-restricted -halt-on-error one-omission.tex
pdflatex -shell-restricted -halt-on-error one-omission.tex
~~~
