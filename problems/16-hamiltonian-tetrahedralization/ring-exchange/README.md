# Joining cycles at a convex polygon

[Paper](../convex-rings.pdf) · [Exact checker and input data](replay.py)

Run the following command from this directory with Python 3.8 or later and
assertions enabled. The program uses the standard library and writes no files.

~~~sh
python3 replay.py
~~~

The program checks the twelve examples of Table 1 in order. A successful run
prints eleven joins and one case that tests the count alone. An assertion
failure or nonzero exit code means the check did not finish successfully.

## Reading the output

| Column | Meaning |
| --- | --- |
| n | Number of spatial vertices, including the apex |
| before | Lengths of the two original dual cycles |
| new | Length of the verified cycle after the flips |
| D | Degree bound $L-B-E$ for the number of good sides |
| R | Refined bound $Q-H-A$ from the gaps at the tree sites |
| G | Actual number of sides with two flexible ends and an eligible incidence |

A dash marks the singleton, where the count does not apply, or the missing
cycle length in the count-only test. In the latter case both bounds and the
actual count vanish. This does not exclude another way to join the cycles.

## Coordinates and tests

The function named `instance` gives projected coordinates and heights,
including the common shifts used to make heights positive. Each label is one
character. A row $(X,Y,h)$ represents the spatial point $(X,Y,1)/h$, and
`p` is the origin. In Example 5.1 the labels `wabzrl` follow the six polygon
vertices in order, `012345` follow the six exterior tips, and `u,x` denote
the two tree sites $s,t$. In Example 5.2 the bottom side is `wa` and the
two tree sites are `x,u`.

The checker enumerates supporting planes, tests polytope vertices and true
edges, reconstructs the links at the polygon and tree sites, and follows the
selected dual edges. Each strict flip is tested in space. The new cells must
agree exactly with those in the proposed order. The checker verifies
incidences, retained contacts, boundary triangles, pairwise intersections
and total volume. All signs and volumes use integers or rational numbers.

The following cases separate the roles of the hypotheses.

* In `locked`, the projected opposite segments miss all six polygon sides.
  A flip on an exterior spoke joins cycles of lengths eight and twelve into
  a cycle of length twenty-one.
* In `pentagon`, the nonsimplicial facet is $\{p,0,j,k,1\}$. Its four
  projected sites are collinear on the outer rim. Every required spoke and
  polygon side belongs to two distinct supporting facets.
* In `charge`, a failed sweep at `v` assigns an angle to `h`, and the
  complementary sector supplies sides `de` and `ef`. In `marked` the
  final cycle retains a step whose ends have boundary faces `p0j` and
  `pj1`. Cutting that step gives the specified path.
* In `low`, the two leaves have disk degree four. The refined count forces
  two good sides. Moving the leaves to the diagonal in `antipodal` gives
  zero good sides.
* In `flat-lock`, the spoke `xz` is a diagonal of a quadrilateral facet.
  This case tests the area criterion with a flat join and one admissible
  local operation. The global true-edge hypothesis fails here.
* For `locked` and `flat-lock`, `construct_annulus` also discards the given
  exterior sites and applies the rational construction of Theorem 4.1.
  It checks all locks, outer convexity and every supporting plane.

These examples test the stated constructions. They do not establish a
Hamiltonian tetrahedralization for arbitrary polytopes.
