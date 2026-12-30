# An eight-site obstruction to paired exterior paths

For the given eight sites and the six pairs of boundary triangles below, **every filling fails**. The augmented dual has no Hamiltonian path, even with free ends and all possible edges added between core cells. Two separate proofs give the same numerical contradiction. The six exterior vertices require at least ten incidences, while the core supplies at most nine.

The exterior vertices can each be replaced with any nonempty group, including a path of any positive number of vertices. Edges inside a group are unrestricted. Between different groups there are no edges. Each edge from a group into the core must meet a tetrahedron owning one of its two marked triangles. The argument allows repeated visits to a group, and either endpoint can lie inside a group.

## Input and scope

Use the integer core of the fourteen-vertex example in the [paper](../../exterior-paths.pdf), divided by 40 and labeled in order $d,A,B,C,c,b,a,D$. The coordinates are

```text
0   ( 2, 2,-1)     1   ( 5, 0, 0)     2   ( 0, 5, 0)     3   ( 0, 0, 0)
4   ( 3, 2, 1)     5   ( 3,-1, 2)     6   (-1, 1, 2)     7   ( 0, 0, 5)
```

A string such as 012 denotes the triangle on those three labels. A four-digit string denotes a tetrahedron. The six pairs in order are

| Exterior label | First triangle | Second triangle |
|---|---|---|
| 0 | 012 | 124 |
| 1 | 013 | 135 |
| 2 | 023 | 236 |
| 3 | 147 | 157 |
| 4 | 247 | 267 |
| 5 | 357 | 367 |

These are exactly the twelve supporting triangles. All eight sites lie on the hull. The 70 sorted tetrahedra are nondegenerate. Lean verifies the integer determinants and support predicates in `EightPoints.lean`.

A core cell owns a triangle when it contains all three labels. The graph has a vertex for each cell. Two distinct cells are adjacent if they share a triangle. A paired exterior vertex is adjacent to the owner of either triangle, giving a single neighbor in the event of common ownership. A Hamiltonian path is a list that visits every graph vertex exactly once, with successive vertices adjacent. No endpoint is prescribed.

The result concerns this marking and these allowed contacts. It does not imply that an unmarked convex polytope fails TOPP 29. The paper constructs a larger convex polytope with six two-cell groups. The Lean theorems concern the core and the prescribed contacts.

## The common path inequality

Let \(s(t)\) be the smaller of two and the number of distinct exterior labels touched by cell \(t\). Call this the number of slots of \(t\). The six independent exterior vertices have total degree at least \(2\cdot 6-2=10\) along a spanning path. Every such incidence uses one of the core slots. A cell can use at most two slots along the path, and both neighbors must be different. Consequently every path would require \(\sum_{t\in T}s(t)\ge10\).

`ExteriorPath.needed` proves this inequality for arbitrary finite lists using a telescoping sum. For uncontracted groups, map each exterior vertex to its group label and keep only the last occurrence of each label. A removed block may put two core vertices next to one another. The core clique allows that step. A retained label can meet only a legal core neighbor. `ExteriorPath.compress` and `EightPoints.expand_obstruction` prove this projection, including the cases of repeated visits and free ends.

## First proof using signed incidences

For \(f=abc\) in increasing order and \(t=f\cup\{v\}\), let \(d_f(t)\) be the sign of \(\det(p_b-p_a,p_c-p_a,p_v-p_a)\). Put \(d_f(t)=0\) for cells that do not own \(f\). Let \(r_f\) be the common inward sign for a supporting triangle, and zero if the sites lie on both sides. The hypothesis `Balanced T` consists of sorted cell labels and the equations

\[
\sum_{t\in T} d_f(t) = r_f
\]

for every one of the 56 triangles. In a tetrahedralization every hull triangle has exactly one owner. Each other triangle has no owner or two owners on opposite sides. `Regular.balance` derives the equations from these owner signs. Here `Regular` refers only to this face condition. No assumption about lifting heights is used. The equations also allow nonnegative integral multiplicities in the slot inequality.

Let \(h(t)\) count supporting triangles owned by \(t\), and put \(L(t)=h(t)-s(t)\). The following identity holds for every sorted tetrahedron. All signs on the right refer to that tetrahedron.

\[
L(t)=-d_{123}-d_{124}+d_{135}+d_{145}-d_{236}-d_{246}+d_{356}+\mathbf 1_{t\in E},
\]
\[
E=\{0145,0246,0356,1237,1456,2456,3456\}.
\]

`EightPoints.all_tests` checks every row and `cell_law` applies the result to any sorted cell. Among the seven triangles only 124, 135 and 236 are supporting. Their inward signs are \(-1,+1,-1\), respectively. Thus the signed part sums to three. Summing \(h(t)\) gives twelve. `EightPoints.sharp_identity` proves

\[
\sum_{t\in T}s(t)+\sum_{t\in T}\mathbf 1_{t\in E}=9.
\]

No enumeration of fillings enters this proof. `EightPoints.no_path` and `EightPoints.no_path_expanded` are the resulting obstructions for the six vertices and the six groups.

## Second proof using nine interior points

No coverage, oriented boundary equation or common-face condition is needed. Assume only that cells have sorted labels and that no two cells share a rational point having strictly positive barycentric coordinates in both. Pairwise disjoint interiors imply this condition since all the tetrahedra are nondegenerate.

Assign one strict interior point to each slot. Each line below gives the cells charged to that point.

| Point | Charged cells |
|---|---|
| (11, 7, −1)/4 | 0123, 0124, 0125, 0126, 0127 |
| (3, 6, −1)/3 | 0123, 0234, 0235, 0236, 0237 |
| (13, 3, 1)/5 | 0134, 0135, 0136, 0137, 1234, 1235, 1236 |
| (9, −1, 5)/3 | 0157, 1245, 1257, 1345, 1357, 1567 |
| (11, 3, 7)/4 | 0147, 1247, 1347, 1457, 1467 |
| (4, −1, 8)/3 | 0357, 1357, 2357, 3457, 3567 |
| (−1, 2, 5)/3 | 0367, 1356, 1367, 2356, 2367, 3467 |
| (−1, 5, 7)/4 | 0267, 1246, 1267, 2346, 2367, 2567 |
| (4, 3, 4)/2 | 0247, 1247, 2347, 2457, 2467 |

The first point has positive barycentric weights \((5,9,5,1)/20\) in 0123. `EightPacking.lean` supplies such integer weights for all 50 charges. `Packing.weights_ok` checks positivity and the three coordinate equations after clearing denominators. `Packing.charges_ok` checks that every cell is charged exactly its slot count. Each point is charged by at most one member of an interior-disjoint family. Summing gives the bound of nine.

`EightPoints.Packing.no_path` and `EightPoints.Packing.no_path_expanded` prove the graph conclusions under this sole separation condition. Their Lean hypothesis `Packing.Disjoint` is stated directly with positive integer barycentric weights at common rational points. The ordinary geometric interpretation uses the elementary fact that a strict convex combination of the four vertices lies in the interior of a nondegenerate simplex.

The independent integer checker also counts all strict containments for the nine points. There are 57, consisting of the 50 assigned charges and exactly one additional containment for each cell in \(E\). This last comparison is an extra computational check.

## Sharpness and limits of the marking

The six cells \(0123,1235,1247,1257,2357,2367\) attain nine slots. `EightPoints.Tests.sharp` proves their signed balance, rational interior separation, capacity nine, and failure even in the core clique. It also proves that deleting **any one** of the six exterior vertices gives a Hamiltonian path using the actual face-adjacency graph, on this same filling.

Adding **any one** of the fifteen possible edges between distinct exterior labels also gives a Hamiltonian path on the same filling. `EightPoints.Tests.each_crossing` checks a witness for each edge. Both sharpness statements concern the original graph with one vertex per exterior label.

`EightPackingTests.lean` certifies separation of all 15 cell pairs with six affine planes. Separately, `check.py` verifies exact common-face intersections and that six times the total volume equals six times the hull volume, both 225. Each cell lies in the hull. The union is closed and a proper missing relatively open part of this full-dimensional hull would have positive volume. These checks therefore certify the geometric filling used for the examples.

## Reproduction

From this directory run the following commands with Lean 4.19.0, zsh and Python 3.9 or later.

```sh
LEAN=/absolute/path/to/lean zsh replay.zsh
python3 -B check.py --census
python3 -B challenge.py
python3 -B discover.py
```

If Lean 4.19.0 is on the search path, `zsh replay.zsh` suffices. The replay puts compiled objects and logs in `.replay`, or in the output directory passed as its first argument. The sources and tests need no external data for the default checks.

`replay.zsh` compiles the modules in dependency order using only Lean and Std with `--trust=0 -j1 -s 40000 -DwarningAsError=true`. It then checks `ImportObstruction.lean` separately and audits the printed axiom reports. Both direct refutations use only `propext` and `Quot.sound`. The uncontracted theorem additionally uses `Classical.choice`. The finite sign, weight and assignment tests use no axioms.

The optional Python census grows one exposed signed face at a time. It found 128 different cell sets with the required owner signs, all passing pairwise separation and volume tests. Of these, 5, 18, 49 and 56 have slot totals 6, 7, 8 and 9 respectively. The Lean proofs are independent of this count.

`challenge.py` tests the checker against corrupted coordinates, pairing, dual signs, barycentric weights and path steps, plus a pair with overlapping interiors. `discover.py` reproduces the seven coefficients by exact simplex pivoting and finds a second valid family of nine rational points. Its search has no role in either proof.

## Credit

Nazeeh Abdul-Hadi directed the TOPP 29 project and its requirements for exact verification. OpenAI Codex developed the two certificates, Lean proofs and independent checks.
