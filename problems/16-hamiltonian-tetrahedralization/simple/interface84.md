# A Hamiltonian two-pole mesh outside the two-height construction

On the [84-vertex integer polytope](../hard-instance/polytope.json), the [ordered certificate](interface84.json) gives a Hamiltonian path on 175 tetrahedra. Every cell contains vertex 10 or 61. No strict regular lifting with at most two exceptional heights, measured relative to any affine function, induces this particular mesh. The same polytope also has a [different Hamiltonian triangulation with two exceptional heights](sparse-weights.md).

## The lifting obstruction

Subtracting an affine function from all lifting heights preserves the lower faces. Thus suppose all but two heights are zero. A strict lower tetrahedron must meet their support. Otherwise its affine support function is zero at four affinely independent points, hence identically zero, and has equality at a fifth zero-height point. Checking all 3,486 vertex pairs on the ordered certificate gives just one hitting pair, $a=10$ and $b=61$. Neither vertex alone meets every cell.

For a true hull triangle $F$ avoiding the poles, write $d_F$ for an affine functional vanishing on its plane and positive on all other vertices. If $pF$ is a strict lower tetrahedron with apex $p$, its supporting affine function is $h_p d_F/d_F(p)$. Evaluation at a further zero-height vertex forces $h_p<0$. Both poles have such a cone. Normalize $h_a=-1$, put $h_b=-r$, and compare the supporting plane with the other pole. An $a$-cone requires $r<d_F(b)/d_F(a)$ and a $b$-cone requires $r>d_F(b)/d_F(a)$. Two actual boundary cones already contradict each other.

| Boundary triangle | Apex | Required inequality |
| --- | --- | --- |
| 13, 16, 20 | 61 | $r>215328838803012059582201/5634537043723216646393>38$ |
| 1, 26, 29 | 10 | $r<59876413259710123963250/2454484195721330621685839<1$ |

This leaves regularity with unrestricted heights undecided.

## Reproduction

Run `python3 check_interface.py` in this directory. Using the published coordinates and the tetrahedra in path order, the dependency-free checker verifies 174 adjacencies, 15,225 pairwise geometric intersections, the exact hull boundary and volume, the hitting pairs, and the determinants in the obstruction. It also reconstructs the 20 tetrahedra incident to both poles from the edges where neighboring hull facets change owner. The saved JSON includes a search report for convenience. The checker recomputes the geometric and numerical conclusions from the cells.

To search the full-fan subclass on the same input, install `z3-solver==4.15.3.0` and run `python3 interface_search.py ../hard-instance/polytope.json 10 61`. It jointly searches facet owners and a path with exact signed face-balance constraints and connectivity cuts. The [membrane characterization](membranes.md) describes the additional fillings needed for a complete two-pole search.

Nazeeh Abdul-Hadi specified the unrestricted research question and the requirement to verify the complete geometric mesh. OpenAI Codex derived the lifting obstruction, constructed the search and independently checked its output.
