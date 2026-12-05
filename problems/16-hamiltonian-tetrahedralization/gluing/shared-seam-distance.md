# Exact flip distance for patches on neighboring seed facets

Take any stacked simplicial seed on b=⌈k/2⌉+2 vertices, k≥4. Insert the [37-triangle disk](shared-seams.md) in any k different seed facets, retaining the seed sides and using private vertices for the disk interiors. For **every choice of the seam identifications and every convex realization**, the exact distance from the set of all pulling tetrahedralizations to a mesh with a Hamiltonian dual path is **k−3 ordinary flips**. The construction uses only forward 2→3 flips. Every successful sequence from a seed-vertex pulling needs at least k−2 forward flips. The exact distance to a mesh with a Hamiltonian dual **cycle** is **k−1**. At k=4 the respective distances are one and three for the [fixed 76-vertex type](shared-seams.py).

## Lower bound with shared seams

Let G be the starting pulling dual. The repeat cost of a spanning walk counts traversals of edges after their first use. Consider any spanning walk and retain the edges it uses an odd number of times, keeping all vertices, including isolates. All vertices other than its two marked endpoints have even degree in this retained graph. For a closed walk mark its starting point. Since the cone dual is subcubic, at an unmarked vertex the retained degree is zero or two.

For a private apex at least k−1 disks are intact. For a seed apex each disk is either intact or has the apex on its boundary. In the latter case some cells survive and there is at most one exit to cells outside that disk. These are the [shared-seam exit counts](shared-seams.md). Exclude any counted disk containing a marked walk endpoint. Each remaining disk contains at least one entire connected component of the odd-edge graph:

* The number of odd exits is even by parity. If it is zero, any component intersecting the disk is confined to it. This handles in particular every counted disk with at most one exit.
* In an intact disk with two odd exits, their incident nodes are distinct neighbors of the missing cubic node s. The internal retained graph consists of one path between the exits, together with any cycles or isolated vertices. If no further component existed, that path would span the disk. Restoring s would close it to a Hamiltonian cycle in the certified non-Hamiltonian graph H. Thus at least one cycle or isolate is confined to the disk.

Different disks have disjoint sets of dual **nodes**, even if they share exterior dual edges. These confined components are therefore all distinct. There is at least one more component, containing a marked endpoint. The walk's used edges of positive even multiplicity must connect the components, so there are at least as many distinct repeated edges as counted endpoint-free disks. This counts components before counting repeated edges; no shared seam is charged twice. At most two disks were excluded for endpoints. Therefore the initial repeat cost is at least k−3 at a private apex and k−2 at a seed apex. A reverse flip never reduces this cost and a forward flip reduces it by at most one. A Hamiltonian path has zero cost. [Flip monotonicity](../factors/trail-flips.md)

## Upper bound in arbitrary orientations

The full boundary dual of the stacked seed has a Hamiltonian cycle: start with the tetrahedron, then lift the cycle through each triangle expansion by traversing the three new nodes between the two old contacts. The seed has k or k+1 facets, so some cycle edge joins two marked facets. Open that edge. The resulting facet path starts and ends at marked facets. Choose any other marked facet D as a distinguished internal visit.

Use the private apex corresponding to canonical template vertex 14 inside D. All ordinary seed triangles on the path survive if unmarked. In each endpoint disk use a spanning path from its prescribed seed-side port to a free end. In D the base triangles are exactly its 33 disk triangles avoiding the apex; they admit a spanning path with **any** two prescribed ports. Explicit local paths are given below. These three visits require no flips. Each of the k−3 other marked visits is internal and intact. For its prescribed incoming and outgoing distinct ports apply the [strict one-flip traversal](../factors/forced-repair.md). Its local angle proof uses only private patch links, so it remains valid beside neighboring patched facets and without a general-position assumption.

The portions join along the seed path because each prescribed port owns its full boundary side, which cones to the intercell contact at the chosen apex. The local two-tetrahedron supports have disjoint open interiors and each strict flip preserves its support's entire boundary. They can therefore be performed in any order even if their disks share seam sides. The concatenation visits every final tetrahedron once and attains the lower bound. With n=b+18k vertices, the initial private apex has degree four, giving 2n−8 cone cells and 2n+k−11 cells in the resulting path.

**Exact pulling path-cover number.** The minimum over apices is ⌈(k−1)/2⌉. The lower bound is the [shared-seam endpoint argument](shared-seams.md). If k is even, all seed facets are patched. Pair consecutive visits of a seed dual Hamiltonian cycle into k/2 pairs, and distinguish one visit. In each ordinary pair join two terminal disk traversals at their mutual port. In the distinguished pair take any spanning path of the damaged disk with an end at the one required port, opening its other end freely, and join the ordinary terminal traversal there. This gives k/2 disjoint paths in the original cone.

If k is odd, one seed triangle is unmarked. Choose an adjacent visit of the seed cycle as the distinguished marked facet. Omitting both visits from the cyclic order leaves k−1 intact disks. Pair successive disks so that the pair on opposite sides of the omitted interval is matched. Join this exceptional pair via the unmarked triangle and the two-port path of the distinguished disk. All other pairs join directly between their terminal traversals. The (k−1)/2 paths cover the original pulling mesh.

## Exact cycle distance

Use the closed spanning-walk repeat cost. Every vertex has even odd-support degree, without exempting any marked endpoint. If the apex is a seed vertex, each of the k tested patches therefore contributes a confined component, giving at least k components. For a private apex the other k−1 patches contribute their confined components. The patch containing the apex has a surviving node: at most 20 triangles of this 21-vertex capped simplicial piece can be incident with its private apex (the link is a simple cycle), whereas the disk has 37 triangles. Its component is distinct from those confined to other patches. Again at least k components require k−1 doubled edges to connect them in the used walk. Monotonicity for the closed cost gives the k−1 lower bound for forward flips before a Hamiltonian cycle.

For attainment, keep the seed dual cycle closed. In one marked face choose apex 14 and use the corresponding private through traversal. Use a single strict flip in every other marked disk to join its two prescribed sides, and retain each unmarked triangle. The cyclic concatenation gives a Hamiltonian cycle with exactly k−1 forward flips.

## Six finite port witnesses

In the first capped template returned by `gluing/assemble.py` from the [canonical facets](../hard-instance/polytope.json), the cap is {0,4,5}. Remove it, sort each of the 37 remaining facet triples increasingly, then sort the triples lexicographically and index them from zero. Port A is side 04, B is 05, and C is 45; their owner indices are 0,1,4. Each row below is an actual list of facet indices. The terminal rows use the whole disk. The through rows use precisely its triangles avoiding vertex 14.

```text
A    0 2 8 16 17 18 12 11 9 5 6 4 7 1 3 15 10 13 14 21 19 20 25 27 28 26 22 24 23 30 29 33 36 34 31 32 35
B    1 3 2 0 5 6 4 7 10 15 16 8 9 11 12 14 13 19 21 23 24 22 18 17 20 25 27 28 26 31 32 35 30 29 33 36 34
C    4 6 5 0 2 3 1 7 10 15 16 8 9 11 12 14 13 19 21 23 24 22 18 17 20 25 27 28 26 31 32 35 30 29 33 36 34
A→B  0 2 8 16 17 20 25 29 30 23 24 32 35 36 33 27 28 34 31 26 22 18 12 11 9 5 6 4 7 10 15 3 1
A→C  0 5 9 8 2 3 1 7 10 15 16 17 20 25 29 30 23 24 32 35 36 33 27 28 34 31 26 22 18 12 11 6 4
B→C  1 7 10 15 3 2 0 5 9 8 16 17 20 25 29 30 23 24 32 35 36 33 27 28 34 31 26 22 18 12 11 6 4
```

Check coverage, distinctness, endpoint ownership and successive side intersections by running the following from the problem folder:

```sh
python3 - <<'PY'
import json, sys
from itertools import pairwise
from pathlib import Path
sys.path.insert(0, 'gluing')
from assemble import read_pieces
facets = json.loads(Path('hard-instance/polytope.json').read_text())['facets']
_, pieces = read_pieces(list(map(frozenset, facets)))
template, cap = pieces[0]
disk = sorted((f for f in template if f != cap), key=sorted)
code = Path('gluing/shared-seam-distance.md').read_text().split('```text\n', 1)[1].split('```', 1)[0]
ports = {'A': {0,4}, 'B': {0,5}, 'C': {4,5}}
for row in code.strip().splitlines():
    label, *indices = row.split()
    path = [disk[int(i)] for i in indices]
    wanted = set(disk) if len(label) == 1 else {f for f in disk if 14 not in f}
    assert set(path) == wanted and len(path) == len(wanted)
    assert ports[label[0]] <= path[0]
    if len(label) > 1:
        assert ports[label[-1]] <= path[-1]
    assert all(len(f & g) == 2 for f,g in pairwise(path))
print('Six shared-seam port paths verified.')
PY
```

Nazeeh Abdul-Hadi selected the unrestricted vertex-only question and the all-mesh requirement for a counterexample. OpenAI Codex derived the shared-seam repeat bound, the orientation-independent assembly and the local path witnesses. The external non-Hamiltonian fragment and forced-flip certificates are linked above. These geometric conclusions lie outside Lean and settle a distance question for this family.
