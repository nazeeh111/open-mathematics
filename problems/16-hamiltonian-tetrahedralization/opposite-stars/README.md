# Opposite passages through edge stars

The [paper](../opposite-stars.pdf) gives the proof for every rim size at
least six. The [LaTeX source](../opposite-stars.tex) includes all diagrams
and references. The exact examples are nonconvex regions with extreme
vertices. The two prescribed boundary faces share the rim edge LZ.

## Reproduce the finite checks

Run these commands here with Python 3.10 or later and assertions enabled.
Only the standard library is needed.

~~~sh
python3 -B family.py
python3 -B visibility.py
python3 -B exhaustive.py
~~~

* **family.py** covers 6 through 17 sectors. It constructs the rational
  rows by the rule in Section 4, clears positive denominators, checks all
  quadruple signs and verifies the hull tests. Interval recursion counts
  common triangulations. A chord is forced when the product of the counts
  on its two sides equals the total. The code checks the resulting pieces,
  replays all five-point flips and compares signed boundary triangles and
  exact volumes with the original star. A subset recursion counts paths
  from the owner of xLZ to the owner of yLZ in the constructed dual.
* **visibility.py** projects the generated rows with exact fractions and
  checks every possible diagonal in both polygons for the same 12 sizes.
  It tests segment crossings and the winding number at the midpoint,
  independently of the height comparisons and the interval recursion.
* **exhaustive.py** covers 6 through 11 sectors. It first considers all
  four-element subsets of vertices, including cells containing xy. For
  every five vertices the signed minors give two disjoint sets with
  intersecting convex hulls. The program excludes a tetrahedron containing
  one set if a prescribed boundary triangle contains the other. It also
  rules out simultaneous choices of two tetrahedra containing opposite
  sets. The search fills an unmatched oriented face at every step. A
  valid filling must have exactly one available owner at the requested
  side of that face. Each extension either supplies a required owner or
  creates a new face to be matched from the opposite side. No pole-link
  or forced-diagonal condition selects the candidates. The search shares
  the coordinate generator, determinant primitives and path counter with
  the family test. Only after enumeration does it compare the successful
  filling to the construction.

| Sectors | All fillings | Fillings without xy | Successful fillings |
| ---: | ---: | ---: | ---: |
| 6 | 11 | 3 | 1 |
| 7 | 13 | 3 | 1 |
| 8 | 15 | 3 | 1 |
| 9 | 43 | 9 | 1 |
| 10 | 49 | 9 | 1 |
| 11 | 55 | 9 | 1 |

Integer labels 0 and 1 are the poles x and y. Labels 2 through m+1
are the cyclic rim beginning at L and ending at Z. Given a row
(u, v, h, g), the affine coordinates are (u, v, h) divided by h+g.
For example, the following prints the seven-sector instance, its
successful tetrahedra and the number of flips from the initial star.

~~~python
from family import Star, example

star = Star(example(1, 1))
_, pieces, _ = star.sections()
cells, flips = star.construct(pieces)
print(star.p)
print(sorted(cells), flips)
~~~

## Lean verification

With Lean 4.19.0 and its standard library run

~~~sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true OppositeStars.lean
~~~

The file checks the local choice of diagonal for at most two marked
sides, the order on four distinct pole cells for three connections,
the rooted-tree count and its bound, and the lower bound for an
abstract list of cell counts and indicators of the central edge.
The only dependencies reported by the five axiom queries are the
standard principles of propositional extensionality and quotient
soundness, with no axioms for the first two. There are no proof holes
or problem-specific axioms. Projection, cutting, gluing, the interpretation
of these combinatorial objects as geometric meshes and the explicit
family are proved in the article.

## Scope

The criterion requires triangular or quadrilateral pieces in the forced
dissection. The examples show the cost of preserving prescribed contacts
in a fixed ball. Their original stars already have Hamiltonian dual cycles.
Consequently the examples do not obstruct a free choice of endpoints
for a convex three-polytope.
