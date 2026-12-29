# Chambers in triangulated spheres

[LaTeX](../chambers.tex) · [PDF](../chambers.pdf) · [arXiv package](../chambers-arxiv.tar.gz) · [Reader’s guide](../guide.md)

The [paper](../chambers.pdf) treats prescribed turns in a triangulated sphere and marked traversals after stacking at a triangular opening. The [companion paper on spanning polygons](../zipper-cycles.pdf) and its [LaTeX source](../zipper-cycles.tex) give the boundary construction when there are no chamber interiors. The [source of the present paper](../chambers.tex) includes its figures.

## Running the checks

Use Python 3.10 or newer with assertions enabled. The programs use only the standard library. Run these commands in this directory.

- `python3 -B verify.py` runs the route and geometric checks, including every input in Table 3.
- `python3 -B wheels.py` runs the separate series for wheels of arbitrary perimeter in Theorem 5.4.
- `python3 -B flat_rungs.py` checks the separate case of a dark sector next to a facet diagonal.
- `python3 -B small.py` reproduces the exhaustive enumeration in Table 2.
- `python3 -B triples.py` enumerates the layouts with one triple described in Section 7.
- `python3 -B verify.py --all` combines the main verifier with both enumerations. Run `wheels.py` and `flat_rungs.py` separately. The two enumerations take most of the running time.

- `python3 -B angular.py` reconstructs the rational 20-site example of Section 5.6 and compares the exact coordinates, contacts and all 16 color extensions with `angular-witness.json`. It checks the mixed triangles, the two connected color classes with cliques, the exterior pairing and the free spoke for the last square. For the two successful extensions it verifies the successive exchanges and final traversals of 39 and 37 cells.
- `python3 -B angular_cuts.py` checks 84,174 angle lists with active masks. Angles are positive integers below the half-turn of 3 through 6 units. Each list totals a full turn and has at least five entries, with the first active among an even number of at least four active entries. Exactly 3,084 cases have a gap failing the cut test, always unique. These finite checks supplement the proof for arbitrary positive angles.

## What is checked

The programs distinguish a boundary coloring from actual paths in the triangle dual, and both from a geometric traversal.

- `regions.py` validates two triangulations of a polygon and the chosen groups of complementary triangles. It constructs the colors and checks that each class is connected after adding all diagonals within each chosen group. It follows the mixed sides, joins distinct circuits at shared chambers and assigns extra ports to dark sectors. Each step records the face index, entering side and leaving side.
- `small.py` labels the boundary in cyclic order starting at zero. The openings are exactly the triples containing zero. It generates all nonempty matchings of the pairs in Section 1, retaining the initial diagonal choices. It requires the ear mark condition, without testing the existence of a filling with no separating triangles. The columns give boundary size, two-ear layouts, three-ear layouts, turns, extra ports, double visits and the breakdown of choices. `triples.py` allows any disjoint pairs of the same kinds and one connected triple containing the central triangle or an ear, or advancing both indices. It reports the three triple types and the number of turns. A triple with the central triangle is counted as central even if it also contains an ear.
- `pivots.json` supplies the eight choices of pivots in Table 1 and `centers.json` supplies ten examples with a quadrangular center. The boundary triangles use the numbering of the examples in the companion paper. Each value gives the single blue opening corner, the two lists of triangles and a list of groups of zero-based indices into the second list. The checker fills each chamber with one interior site, checks the three-cycles and tests all three turns.
- `short.py` tests the shortening in Proposition 2.6 and its extension to a triple advancing only one list. It also checks the three-cycles after inserting a single site per chamber. A separate example in `verify.py` exercises the second case of Proposition 2.6 with two higher-degree middle sites.
- `ladders.py` implements fourteen routing requests per ladder length. It checks disjointness, adjacency, the indicated ends and any extra port for two through 64 columns. The independent path search in `verify.py` checks 20 requests on a four-sided chamber and 25 on a five-sided chamber. Each has an inner polygon with the same number of sides and one central site. In the quadrangle test the four-port requests specify two consecutive corners. In the pentagon test each two-port request specifies a third port leaving two nonconsecutive spare ports.
- `family.py` constructs the rational examples of Theorem 5.1. It reports the parameters, site and blocked triangle counts, exponents for the crease weight and inverse perturbation, and the pairs of dual cycle lengths and final cell counts for singleton opening corners A, B and C. The four inputs reproduce Table 3.
- `pentagons.py` constructs the examples of Proposition 5.2 with 1, 2, 4 and 7 pentagonal chambers. At each addition it finds a current owner and tests the crossing in homogeneous coordinates. It reports final cell counts and the number of additions at owners created by earlier exchanges, in opening corner order.
- `dark.py` checks two rational realizations with a missed port on each side of a single dark triangle. It makes the direct or two-step repair and continues at the resulting owners. In the second realization the four spokes are initially blocked. Either rung allows the first exchange, after which an appropriate spoke is free.
- `flat_rungs.py` changes the crease at one of the two rungs of the first dark-sector realization. It checks the new supporting planes with exactly one coplanar pair, then performs both direct repairs at that rung. It repeats the test with the other rung flattened instead.
- `wheels.py` realizes the prescribed perimeter lists (5), (6, 7), (6, 13, 14) and (25). The checks include the three turns, the contacts, the angular cuts for additions, and the final meshes.
- `stars.py` tests the reservation rule of Section 6 on a 15-site rational example. It checks the contact-preserving lengthening on two overlapping squares in a ladder, and simultaneous replacements of the three-node passages in rational bipyramids. The last example combines a strict exchange, a flat exchange and an aligned switch in one mesh.

The geometric examples use integer homogeneous determinants and rational volumes. Their tests include support planes, the stacking point, incidences on both sides of shared faces, boundary triangles, volume sums, the traversal and its end contacts. The two chamber families check the full classification of blocked triangles. Some checks apply only to particular families. In particular the additions in the pentagonal examples use a search for successful local exchanges on those inputs. The proof for general sectors and the use of the Tutte path theorem in general chambers do not depend on a search.
