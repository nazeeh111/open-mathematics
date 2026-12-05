# Exact distance one on the 84-vertex integer example

Every pulling apex of the [specified integer polytope](../hard-instance/) fails. At apex 10, flip the two cells {10,55,58,62} and {10,58,61,62} at their common triangle {10,58,62}. The replacement consists of the three tetrahedra about the edge {55,61} over the three edges of that triangle. The resulting 161 cells have a Hamiltonian face-adjacency order. In particular, the minimum flip distance **from the set of all pullings to the set of Hamiltonian tetrahedralizations is exactly one on this realization**. This distance statement uses the coordinates; a [different 157-cell construction](../gluing/) works for every realization of the type.

The [certificate](apex10.json) gives the complete path. Run `python3 check_repair.py` here. The checker reconstructs all 160 old cells from the facets avoiding vertex 10, compares the exact set difference, and calls the independent integer-arithmetic verifier on the resulting cells. It checks all 12,880 pair intersections, the boundary, volume, cell distinctness and all path edges. For the lower bound run `python3 ../hard-instance/verify.py`, which rules out each of the 84 zero-flip choices. By the [path-cover inequality](flip-distance.md), the unflipped dual at apex 10 has minimum path-cover number exactly two.

## The search criterion

Choose disjoint pairs of face-neighboring cells, each pair forming a convex triangular bipyramid admitting a strict two-to-three flip. Regard each pair as one region. If the region adjacency graph has a spanning path, some subset of these disjoint flips yields a Hamiltonian tetrahedralization. To see this, a path through a two-cell region prescribes at most two distinct outer faces. When they are on opposite old cells, traverse both old cells. When both are on one old cell, they correspond to different equatorial edge labels: flip and traverse the three-cell clique between those terminals. With one prescribed contact the two old cells suffice. Since every choice preserves the triangulated exterior of the region, they can be made independently. ∎

The optional finder `repair.py` uses Z3 (4.15.3 in the verified run), with a Boolean variable for each candidate pair and each potential path edge. Chosen pairs form a matching. Degree two on each contracted region and a dummy endpoint vertex gives a collection of cycles. The solver rejects disconnected assignments by adding a cut clause until it finds one cycle. Removing the dummy gives the path, and the region argument lifts it. The optional published-fragments switch uses the intact-fragment endpoint requirement from the original obstruction. Reproducing a search is optional for verification, and a timeout leaves the corresponding search undecided.

```sh
python3 repair.py ../hard-instance/polytope.json found.json --budget 1 --seconds 120 --apices 10 --published-fragments
python3 check_repair.py ../hard-instance/polytope.json found.json
```

The [one-round criterion](cone-flip-round.md) also proves necessity and computes the minimum number of disjoint moves from a cone.
