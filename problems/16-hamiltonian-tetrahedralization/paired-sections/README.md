# Paired caps and triangular sections

[Paper](../paired-sections.pdf) · [LaTeX](../paired-sections.tex) · [arXiv source](../paired-sections-arxiv.tar.gz) · [Guide](../guide.md)

Each cap consists of two tetrahedra added beyond a pair of adjacent
triangular facets. We call it lost if either cell disappears. A
retained section is a specified triangle that is still a face of
the mesh. All the exact examples are in general position. The
negative conclusions concern retention or size constraints. Both
families have traversals on the original vertices.

## Results

For even k at least four, the strip has 9k + 3 vertices, k earlier
triangular sections and 4k − 1 caps. A cap inside a piece costs one
and a cap between pieces costs two. With at least r sections required
and an allowed loss of weight d, the minimum number of paths covering
the dual is

```text
max(1, ceil((r-d)/2)).
```

The lower bound holds over all meshes. The construction attaining
it keeps every cap between pieces. On 75 vertices one can keep
all 31 caps with two of the eight sections. Keeping all eight
sections costs six in lost weight.

In the second family every old facet belongs to a pair. For even
k at least eight, the new hull has n = 9k + 2 vertices. If t is
the number of cells, b the number of **unweighted** lost caps
and p the number of covering paths, then

```text
3t + 20(b+p) >= 55k.
```

There is a traversal using 2n − 8 cells. Any traversal on at most
that many cells loses at least ceil((k−8)/20) caps.

The last theorem allows an arbitrary simple sphere quadrangulation
with one center in each quadrangle. Under the supporting-plane
condition, pulling at a center works for exactly four of the six
pairs of its incident triangles. One local change suffices for
each remaining pair. This permits polygonal facets.

## Reproduction

Use Python 3.10 or later with assertions enabled. The code uses
only the standard library and constructs the actual coordinates.

```sh
python3 -B check.py
python3 -B square.py
```

- `geometry.py` builds the two host families, the seven-vertex
  pieces and the caps. Each integer row (w,x,y,z) represents the
  affine point (x/w,y/w,z/w). The powers of two used for the
  two construction stages are found by strict determinant tests.
  A final integer Vandermonde perturbation ensures that no four
  vertices are coplanar. The function `family(k, full)` uses
  `False` for the strip and `True` for the fully paired hull.
- `orders.py` constructs the actual paths for the strip from
  the local lists in the paper. Each auxiliary symbol is expanded
  to two cells in the appropriate order.
- `check.py` uses a second determinant implementation to verify
  the local sectors, the six crossings, and the old and final
  boundary supports. It checks all 25, 49 and 81 combinations
  0 ≤ r,d ≤ k for k = 4, 6 and 8. Equal choices of the actual
  section count and cap losses use the same construction,
  so the geometric replay is shared across repeated choices.
  It tests signed face cancellations, actual retained caps,
  retained section labels and every traversal edge. At k = 4
  it also checks the exact volume and separation of every pair
  of cells. Three deliberately damaged orders are rejected.
- `square.py` constructs a covering trail in the quadrangulation
  and lifts it to a path in the actual mesh. At k = 8 it checks
  all 216 requests at all 36 cap vertices of a 74-vertex hull.
  There are 144 unchanged pulls of 140 cells, counted with their
  end requests, and 72 paths of 141 cells after a strict exchange.
  At k = 12 it checks all six requests at four centers.

To obtain a particular certificate in Python, the following
builds the 75-vertex example with five sections and loss one.

```python
from geometry import family
from orders import lifted

points, old, hull, groups, pairs, labels, caps, scales = family(8, False)
paths, sections, lost = lifted(8, groups, labels, caps, 5, 1)
assert len(paths) == 2 and len(sections) == 5 and len(lost) == 1
```

The computations are finite checks of explicit constructions.
The proofs in the paper apply at arbitrary size. No Lean proof
of this manuscript is claimed. The unrestricted question in
[TOPP 29](https://topp.openproblem.net/p29) remains open.

## Paper

Compile the single source from the parent directory using
pdfLaTeX three times. The five diagrams and bibliography are
included in the file. Shell escape is unnecessary.

Nazeeh Abdul-Hadi chose the problem, directed the research and
specified the requirements for exact geometry, verification
and publication. OpenAI Codex developed the proofs, programs
and manuscript and ran the checks.
