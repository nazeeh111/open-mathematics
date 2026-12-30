# Closing prescribed exterior paths around a bipyramid

[Paper](../paired-cycles.pdf) · [LaTeX](../paired-cycles.tex) · [arXiv source](../paired-cycles-arxiv.tar.gz) · [Lean verification](lean/README.md)

A rim edge has one triangle at each pole. A **mark** on the edge means an exterior path joins those two triangles. A cycle must use both contacts of that path. An open traversal can leave one contact unused if the path comes first or last.

A nonplanar rim with seven or more sites permits closure for **every** set of marks. A planar rim permits at most two. The smaller exceptions are in Theorem 1.1. With $k\ge3$ marks, the minimum number of tetrahedra avoiding both poles, whenever finite, is $\lceil 2(k-2)/3\rceil$ or one more. Theorem 1.2 characterizes the difference by the locations of the sites off a plane. Section 8 gives the optimum for open paths. Section 10 uses the cycle construction to shorten a block of a fan with two prescribed end faces.

The results concern this particular pairing of boundary triangles. [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Run an example

Use Python 3.10 or newer with assertions enabled. From this directory run

```sh
python3 -B examples.py
```

This verifies both orders on the nine-vertex polytope with a quadrilateral facet, checks the strict six-site obstruction, rejects three damaged tours and tests integer examples through twelve sites. For example, a path exists in the following eight-vertex core with six marks. A cycle exists as soon as we remove one mark.

```python
from cost import cycle_cost
from fast import solve_fast, path_fast

a, b = (0,0,-4), (0,0,4)
v = [(-2,-2,-1), (-1,-2,-1), (1,0,-1), (0,1,1), (-1,1,0), (-2,-1,0)]
assert cycle_cost(v, range(6)) is None
assert solve_fast(a, b, v, range(6)) is None
width, order = path_fast(a, b, v, range(6))
assert width is None and len(order) == 14
cost, cycle = solve_fast(a, b, v, range(5))
assert cost == 2 and len(cycle) == 15
```

There are fourteen entries in the open order, comprising eight cells and six exterior intervals. The closed order after deleting one mark has ten cells and five intervals.

### Inputs and outputs

* Use integers or `fractions.Fraction`. Supply a valid convex bipyramid with its sites numbered from zero in rim order. Name the poles so that the determinant of $v_i-a,v_j-a,v_k-a$ is positive whenever $i<j<k$. A mark $i$ is on the edge from $i$ to $i+1$ modulo the rim size.
* [cost.py](cost.py) implements the linear decision procedures. `cycle_cost` returns the least rim cost, or `None` if no cycle exists. `span` returns a start, split and end as unwrapped indices, or `None` if no split exists. Failure of the split rules out only open traversals **keeping** the pole edge.
* [fast.py](fast.py) constructs a shortest open order or an optimal cycle without the pole edge. The open return value is the span (possibly `None`) and the order. The closed return value is `None` on failure and otherwise the rim cost and cyclic order. A tetrahedron has four labels, with poles encoded by $-2,-1$. A pair of labels stands for a marked interval. Substitute that exterior path in the direction required by the neighboring owners.
* [construct.py](construct.py) gives a second construction by interval search. [path.py](path.py) tries arcs and splits directly. These reference solvers check all pole-triple signs as well. Both cycle constructors forbid the pole edge. This matters only without marks. In that case the axial cycle on the cells $ABi(i+1)$ always has minimum total size. At three sites it is the only option, so `cycle_cost` returns zero while the cycle constructors return `None`.
* The cycle checker verifies the entire oriented shell, opposite internal incidences, distinct cells, the two marked contacts and every step including closure. No solver perturbs coordinates.

## Reproduce the finite proof steps

```sh
python3 -B nonagon.py
python3 -B verify.py
python3 -B realize.py
python3 -B heptagon.py
python3 -B rotations.py
python3 -B propagate.py
python3 -B full.py
```

| Check | What is tested |
|---|---|
| [nonagon.py](nonagon.py) | Ordered moves and cyclic lists P, H, J, X and Y, the complete five- and six-site packet tables, and both sharp nonagons. |
| [verify.py](verify.py) | Signed-face search, including 40,466 completed lists across all 547 six-site words. The full costs are three on 348 words, four on 84 and impossible on 115. Every genuine filling without the pole edge occurs in this search. |
| [realize.py](realize.py) | All strict words through size six up to global sign and exclusion on the 83 completed lists of the strict example. |
| [heptagon.py](heptagon.py) | All 68,405 seven-site words, including zeros. Both reflected and rotation-only tests are run. |
| [rotations.py](rotations.py) | Two strict integer examples force 21 choices among the 28 signed rotations of the specified two patterns. |
| [propagate.py](propagate.py) | A nonflat nonagon splits into a pentagon and a hexagon with cycles, or admits one of the two explicit cost-six constructions. |
| [full.py](full.py) | Repeating the nonagon test for the smaller cost leaves four cyclic sign patterns. Binary masks at 12 and 15 sites verify the plane overlap step. |

The counts do not assume realizability of all formal sign data. The paper proves the packet law from the geometry and verifies that the lists give actual fillings. The programs treat every zero as a zero.

## Additional checks

```sh
python3 -B exposure.py
python3 -B bases.py
python3 -B dissection.py
python3 -B stress.py
python3 -B compare.py
python3 -B lean/check.py
```

[Exposure](exposure.py) shows why certifying one sector does not by itself expose both ends of a larger block. The [base tests](bases.py) compare oriented candidates at sizes four to six. The [partial](dissection.py) and [full](stress.py) comparisons test 26,528 and 325 inputs respectively. [Method comparisons](compare.py) check agreement between both approaches on 1,144 inputs and run the faster algorithms on 600 more through 87 sites.

Only the Python standard library is needed before the last command. For that command, use Lean 4.19.0 or add `--lean /path/to/lean`. The [formal scope](lean/README.md) covers five- and seven-site sign words including zeros, signed incidence and traversal certificates, and the stated catalogue bounds. General space geometry, induction and TOPP 29 are outside that verification.
