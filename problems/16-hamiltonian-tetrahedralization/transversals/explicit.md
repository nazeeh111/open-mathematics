# A rational example with 50 vertices

The [anchor file](anchors.json) specifies 16 cyclic rim labels and two poles. The [C++ verifier/generator](anchors.cpp) checks the 3,060 quadruple determinants, the 32 strict bipyramid supporting triangles, and all 41,351,310 matchings of five disjoint pairs. The [cluster generator](construct.py) completes the example with rational coordinates and a Hamiltonian cycle. Its radius bounds below show that *no* tetrahedralization of these 50 vertices can be traversed by one line.

## Why integer anchors give a certified radius

For a line through a,b use the six coordinates (d,m)=(b−a,a×b). The symmetric nondegenerate bilinear form on these pairs is
$$J((d,m),(d',m'))=d\cdot m'+m\cdot d'.$$
Line coordinates are nonzero and isotropic. Intersecting lines are orthogonal for J, since the reciprocal product of the two secants ab and cd is the oriented volume determinant of a,b,c,d. If the Gram matrix of five secants for J has nonzero determinant, they span a nondegenerate five-dimensional subspace. Its orthogonal complement is a nondegenerate line and contains no nonzero isotropic vector. The five secants then have no common intersecting line.

All Gram entries of the integer anchors are integers. The certificate tests nonsingularity modulo 2³¹−1, so each tested real determinant has absolute value at least one. Let B be two more than the largest absolute anchor coordinate. Use
$$r=1/(2^{50}B^{15}),\qquad \varepsilon=r^2/[16(4B+1)].$$
Moving each endpoint by at most r in Euclidean norm changes each orientation determinant by at most 144 B²r. Indeed its three difference vectors have entries at most 2B, each change has entries at most 2r, and the telescoping difference has three terms of six products each. Every Gram entry has absolute value at most 48 B³, before and after the move. Expanding the five-by-five determinant and telescoping each product bounds its absolute change by
$$120\cdot5\cdot(48B^3)^4\cdot144B^2 r<1.$$
Thus all the tested Gram determinants stay nonzero. The four-point determinant bound itself is also less than one. Consequently no plane can meet four closed r-balls; taking any fourth anchor shows no line can meet three. Distinct integer anchors have separation at least one, and their diameter is less than 4B. These are precisely the three separation requirements and the radius bound used in the [15-caps-per-line proof](clusters.md).

## Building and checking the 32 stackings

From a current target face abc stack near its anchor a. Put w=(b−a)+(c−a), and take a signed coordinate unit vector n pointing strictly beyond the face plane. The generator tries the point
$$a+\eta w+\eta^2 n+\eta^3(b-a)$$
at successively smaller positive dyadic steps. For small η it lies strictly beyond abc. For any other supporting facet through a the linear term is strictly inward because that facet omits b or c. Off a facet through a, strictness at a persists. The three displacement directions are independent, so this curve cannot lie in a plane of three earlier vertices for an interval of steps. Exact tests ensure that the selected step keeps general position, sees exactly the target facet, and moves by less than ε. All triangle orientations are tested with integer homogeneous coordinates. Stack first on the original top facet, then on the new facet containing a, the first new vertex, and the top. The resulting cap has its three vertices in the required ball.

The starting 16-cell cycle goes around the pole-to-pole edge. At each stacking the algorithm replaces the cell behind the selected face by three cells in a cycle-compatible order, using the geometric degree-three restoration proof. The final 80 distinct cells share triangles at every consecutive pair, including closure. The 16 protected facets exceed the upper bound of 15 served by any one line, independently of how the polytope is tetrahedralized.

Run in this directory with a C++17 compiler and Python 3:

```sh
mkdir -p .work
c++ -std=c++17 -O3 anchors.cpp -o .work/anchors
.work/anchors > .work/anchors.json
cmp anchors.json .work/anchors.json
python3 construct.py --output .work/fixture.json
```

The optional JSON contains the exact rational vertices, complete facet list, cap labels and ordered tetrahedra. The line-cover bound is certified by the integer anchor calculation and the geometric proof, without sampling possible lines.

On the verified run the exported 50-vertex JSON had SHA-256 `538080758eae303979b0f24b5e49d59aefab39189fbff7cad942433ea6c8481a`. The generator tests general-position predicates first modulo an odd prime and rechecks any zero residue over the integers. Hull sidedness uses exact signs throughout.

The [compressed 50-vertex fixture](cluster50.json.gz) can also be checked directly with `python3 verify_fixture.py`. This checks cap membership and radii, clears the common denominator and calls the independent integer intersection/volume verifier on every cell pair and on the cycle closure. It does not rely on the stacker's ordering of the intermediate hulls.
