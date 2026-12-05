# One flip from a pull on the 283-vertex type

For every general-position realization of the [283-vertex decorated boundary](corner-gap.md), the minimum number of ordinary geometric flips from a vertex cone to a tetrahedralization with a Hamiltonian face-adjacency path is **one**. The lower bound follows from the obstruction at every pulling apex. For the upper bound, two candidate forward flips have complementary geometric conditions. Both admit the necessary path with the exterior cells fixed.

## Two possible visits through seed facet 42

Use the labels of the [66-vertex seed](traceable-boundary-example.json). Its stored Hamiltonian facet order visits facet 42 between 46 and 45 and ends at 41. Facets 41 and 42 share an edge. Keeping the prefix through 42 and reversing the entire suffix therefore gives another Hamiltonian order, now using the contacts with 46 and 41 at 42. Both orders concern paths among seed facets.

Facet 42 has corners 24, 25 and 27. Its octahedral replacement has opposite vertices 143, 144 and 145 and four stacking tips 146 through 149. The triangle $U=\{27,143,144\}$ survives as a true hull facet. Across side $\{143,144\}$ its neighboring triangle has third vertex 149. Across $\{27,144\}$ the third vertex is 147. The remaining neighbor has a third, distinct tip.

Consider the two rows of this table. At apex $q$ the old cells are $qU$ and the cone over the neighboring facet whose third vertex is the other tip. The seam lists their common triangle; the axis lists their opposite vertices.

| Pulling apex | Contacts at seed facet 42 | Seam | Axis |
|---|---|---|---|
| 149 | 45 and 46 | 27, 144, 149 | 143, 147 |
| 147 | 41 and 46 | 143, 144, 147 | 27, 149 |

By the [reciprocal facet-neighbor flip lemma](../descent/facet-neighbor-flips.md), exactly one row is a legal strict $2\to3$ move in general position. The comparison of these two rows only needs the four vertices 27, 143, 147 and 149 to be noncoplanar. This argument leaves realizations with that tie undecided.

## The Hamiltonian orders after the move

The [path checker](traceable-one-flip.py) reconstructs both candidate orders using only the labeled boundary and the two seed orders. For each unaffected group it finds a path through all its cone cells between the two prescribed contacts. At either end of the seed order the original facet is undecorated and contributes its single cell. At facet 42 the checker finds a path between the prescribed contacts in the group with $qU$ omitted. It also verifies a spanning path between the same contacts in the group obtained by replacing the two old cells with the three tetrahedra around the proposed axis.

Concatenation visits all 560 cells of the formal replacement exactly once, with three common vertices at every step. Those incidence checks depend only on the labels. Choosing the row whose flip is strict gives a geometric tetrahedralization with that order. This finite verification suffices for every general-position realization of this particular boundary type.

On the [integer realization](traceable-cover-coordinates.json), the second row is strict. The cells $\{27,143,144,147\}$ and $\{143,144,147,149\}$ are removed from the 559-cell cone at 147. The checker verifies the segment–triangle crossing, the boundary triangles, the opposite signs across each internal face, and exact hull volume. Run `python3 factors/traceable-one-flip.py` from this problem folder.

Nazeeh Abdul-Hadi selected the vertex-only problem and specified that any counterexample must exclude every tetrahedralization. OpenAI Codex found the two seed orders and complementary flips and implemented the integer and path checks. The proof uses the written reciprocal flip lemma and finite Python calculations. It is outside the current Lean verification.
