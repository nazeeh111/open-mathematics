# An explicit panel size for four owners

The [bound calculator](owner-packing-bound.py) takes the rational [host and protected footprints](owner-panels.py) and computes sufficient constants for the [meridian packing estimate](owner-meridians.md). Running `python3 simple/owner-packing-bound.py 4` from the problem folder builds only the small host and template.

For four marked vertices, 17 disjoint panels suffice. With $D$ bounding the final diameter, $\eta$ the owner-axis transversality bound, $A_0$ a lower bound for every roof parallelogram area, and $\ell/N$ a lower bound for each projected protected-edge length, the checker gives
\[
D=8,\qquad \eta=1/4096,\qquad A_0=1/8192,\qquad \ell=1/524288.
\]
The `--pooled` option implements the [polynomial-growth variant](owner-growth.md) with double the number of panels and a single circle budget per owner pair across all transverse panels. The four possible oriented grid triangle shapes give 216 unoriented edge directions. All six permutations of every host triangle were included in the bounds. The resulting sufficient odd grid side is **62,755,823,338,759,894,597,633**. On the 73-vertex host, the final vertex count is
\[
73+17\big((N+1)^2+36N^2\big)
=2477186525280228242146534226658250583968044810993.
\]
These are conservative counts. The calculation does not generate this entire polytope.

## Rational bounds

* For any three distinct panels write $n_i$ for unit plane normals. A lower bound for $|\det(n_1,n_2,n_3)|$ is obtained by dividing the raw determinant by the product of the raw normals' $\ell^1$ norms. Take one quarter of the smallest resulting value, rounded down to a power of two, for $\eta$. For every unit axis $w$, at most two panels have $|n_i\cdot w|<\eta$: expansion along $w$ would otherwise give a triple determinant at most $3\eta$. Thus $k+2\binom{k}{2}+1$ disjoint panels leave one with no marked vertex and with good transversality for every pair.
* Every projected point lies in the host body. A diameter bound for these and all final points is obtained by summing the three host coordinate spans, rounding up, and adding 2 for displacements of at most one. The same bound applies to the roof parallelogram, whose grid cells have diameter at most $D/N$.
* Map the reference points $(6,8),(-9,1),(1,-8)$ to the three chosen host corners and denote the two derivative vectors of this affine map by $X,Y$. The normalized square $[-1,1]^2$ is strictly inside the triangle. Its image has area at least $4\lVert X\times Y\rVert_\infty$. For a template edge with displacement $(u,v)$ in one normalized unit-square triangle, its projected length in a grid cell is at least $2\lVert uX+vY\rVert_\infty/N$. The checker takes the minimum over the fixed template edges, shapes and chart choices and rounds each lower bound down to a power of two.

As in the main proof, let $m$ bound the number of footprint directions and put $B=\binom{k}{2}$. Use
\[
\delta=\frac{A_0}{16mBD},\qquad
\beta=\frac{\eta\delta\ell}{2D^2},\qquad
N\ge\max\{3,D/\delta,28B/\beta\}
\]
with $N$ odd. For each owner pair its line intersects the chosen panel plane. Each of the $m$ lines through this intersection parallel to a footprint direction costs a strip of half-width $\delta$. A cell touching such a strip lies inside the doubled strip; the intersection of a doubled strip with the parallelogram has area at most $4\delta D$ by slicing perpendicular to the strip. The combined area charge is at most $A_0/4$. Since all $N^2$ cells have equal area, at least $3N^2/4$ cells avoid all strips.

Flatten the constructions to make the **total Euclidean displacement** of every final vertex from its assigned planar footprint at most
\[
H=\min\left(1,\frac{\eta\delta\ell}{8DN}\right).
\]
This is a budget on total displacement, including both roof and attachment perturbations. For a unit owner axis $w$ through $p$ and an undisplaced protected edge from $u$ to $v$ in a good grid cell, $|w\cdot((u-p)\times(v-u))|\ge\eta\delta\ell/N$. Indeed, project $p$ along $w$ onto the panel plane; the expression is the planar signed area times $|w\cdot n|$. The distance from that projected point to the edge's full supporting line is at least $\delta$. Moving the two edge endpoints by at most $H$ changes the expression by at most $3DH$ (expand the first factor against the old edge, then the perturbed first factor against the edge difference). Here $p$ and $w$ are the actual owner point and axis throughout. The angular width of the actual edge is at least the resulting absolute determinant divided by $D^2$, hence at least $\beta/N$.

For each owner pair the disjoint meridian intervals bound the number of mixed good disks by $2\pi N/\beta<7N/\beta$. Even choosing just one protected triangle disk per good grid cell yields at least $3N^2/4-7BN/\beta\ge N^2/2$ monochromatic disks in the clean panel. For the four-owner parameters, $\delta=1/1358954496$, $\beta=1/373546567492618420224$, and the sufficient total displacement budget is $H=1/11721111199183455608611990969922860294864896$.

## Pooled chart bounds

With `--pooled`, the generator uses $J=2(k+2B+1)$ panels. At least half remain clean and transverse for all marked pairs. For $\ell^1$-normalized panel normals $w_i$, the permitted $\eta$ is the largest dyadic power below or equal to the minimum over triples of
\[
\frac{|\det(w_i,w_j,w_l)|}{2(\|w_j\times w_l\|_1+\|w_l\times w_i\|_1+\|w_i\times w_j\|_1)}.
\]
Cramer’s rule expresses any unit direction as the sum of those cross products times its three evaluations, divided by the determinant. Thus at least one evaluation in each triple has magnitude at least $\eta$, also for the Euclidean unit normals. On the doubled host the generator checks that each pre-rounding ratio is at least $1/(1000n_0^2)$, with $n_0=4\lceil J/4\rceil$. The [growth proof](owner-growth.md) explains the limiting normal bound.

Strip areas are charged in the normalized square $[-1,1]^2$ of area 4 and diameter less than 3. Take $\delta_0=1/(12mB)$. If $N\ge3/\delta_0$, the reference-grid cells meeting a strip fit inside its doubled strip, and $mB$ doubled strips occupy at most $4\delta_0(3)mB=1$. Let $C_0$ be twice the minimum infinity norm of an edge vector in the four unit-square footprint shapes, and $J_0=\min\lVert X\times Y\rVert_\infty$ over chart choices. Within any retained cell the reference-plane determinant has magnitude at least $\delta_0 C_0/N$. The chart multiplies this oriented area by its Jacobian, which is at least $J_0$. Thus $\beta=\eta J_0\delta_0 C_0/(2D^2)$ suffices with $H\le\min(1,\eta J_0\delta_0 C_0/(8DN))$. All good panels share the same circle budget for each pair, so the smallest odd $N\ge\max(3,3/\delta_0,56B/(J\beta))$ bounds the combined wide-edge count by $JN^2/8$.

The exact four-owner regression for `python3 simple/owner-packing-bound.py 4 --pooled` gives $D=8$, $\eta=1/4096$, $J_0=58/2578203$, $C_0=43312466/51180424439$, $m=216$, and $\delta_0=1/15552$. It checks $\beta=628030757/268978251707534970137346048$, $N=4232496557289571145$, and **22535846101194834573170419064240587507484 vertices**. These counts use the 140-vertex, 34-panel host; the earlier four-owner calculation uses 17 panels.

Nazeeh Abdul-Hadi specified the vertex-only Hamiltonian tetrahedralization question and its all-mesh counterexample standard. OpenAI Codex derived and checked these rational parameter bounds. They are sufficient parameters for the panel construction; the calculation is outside the current Lean formalization.
