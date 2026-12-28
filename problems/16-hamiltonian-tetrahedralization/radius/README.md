# Exact repair radii for two omissions

Read the [paper](../repair-radius.pdf) or its [standalone LaTeX source](../repair-radius.tex). The results concern a prescribed partial path in a particular family of cone tetrahedralizations. Each cone also admits a spanning path. The general existence problem in [TOPP 29](https://topp.openproblem.net/p29) remains open.

## What the two distances mean

For each positive integer $s$, the example has $45+70s$ vertices including the cone vertex. Write $L=2s+2$. All distances are from the same five cells in the initial dual graph.

* The **selection radius** is $L$. Inside a ball, one may use any filling on the original vertices with the same triangulated boundary. Two faces per cell must be marked, preserving the old boundary contacts. Separate paths and cycles are allowed.
* The **traversal radius** is $L+2$ for the first four examples and $L+3$ thereafter. Here the mesh remains the original cone. A single spanning path must retain the end contacts and the pair of marked faces at every cell outside the ball.

The paper leaves open whether a different filling can give a single path already at radius $L$.

## Reproduce

Use Python 3.10 or newer with the standard library. Run from this directory with assertions enabled.

~~~sh
python3 verify_source.py
python3 local_check.py
python3 frozen.py
python3 replay.py --radius 0
python3 replay.py --radius 4
~~~

* **verify_source.py** compares the LaTeX data with the code and [seed file](overlap.json). It checks both seed tables, the two orders, the cap rings and poles, the routes, the finite coloring certificates and the data underlying the four diagrams. Keep the source one directory above the script.
* **local_check.py** independently enumerates signed-boundary candidates for the eight local points and checks their possible face marks. With the original last point, none of nine candidates admits the contacts. With the comparison point, two of seventeen do. Every filling must meet these signed-face constraints. The positive nine-cell path is checked separately by strict flips.
* **frozen.py** builds the dual graphs directly from side marks, without spatial coordinates. It checks the shorter and longer cycles, the two early exclusions by color propagation, the four closer traversals and the forced monochromatic cycles in rounds three and five. It also checks how the distances of retained triangles grow. Its default five rounds give traversal radii 6, 8, 10, 12 and 15. The paper proves persistence after round five.
* **replay.py** checks the spatial construction with integer determinants. Radius zero checks the seed, both two-flip repairs, the four-flip comparison, the seven separation tests and the disk used in each substitution. A positive request $r$ chooses $s=\max(1,\lfloor r/2\rfloor)$, so the obstruction holds through radius $r$. The default request is 2.

The last script tests all 52,360 quadruples of the 35-point seed. For each expanded example it constructs a rational perturbation and checks residues giving a nonzero Vandermonde determinant for every quadruple. It checks the supporting planes, both orders, the progress at each side and the switch at radius $L$. It counts differences from the spanning order obtained by lifting the full seed cycle. In rounds one to four the closer orders in the paper are checked by **frozen.py**.

| Requested radius | Rounds | Vertices | Completed sphere triangles | Selection radius | Traversal radius |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 115 | 224 | 4 | 6 |
| 4 | 2 | 185 | 364 | 6 | 8 |
| 6 | 3 | 255 | 504 | 8 | 10 |
| 10 | 5 | 395 | 784 | 12 | 15 |

To repeat the larger geometric run and extend the graph checks, use

~~~sh
python3 replay.py --radius 10
python3 frozen.py --rounds 7
~~~

The geometric replay can take several minutes for larger examples. The scripts build data in memory and use a finite symbol pool. They check finite certificates. The exclusion over arbitrary fillings at every radius follows from the geometric argument in the paper.

## Typeset

The source uses amsart, amsmath, amssymb, booktabs, microtype, TikZ with its calc library and hyperref. It contains the bibliography and figures. From the directory containing the source, run

~~~sh
pdflatex -shell-restricted -halt-on-error repair-radius.tex
pdflatex -shell-restricted -halt-on-error repair-radius.tex
pdflatex -shell-restricted -halt-on-error repair-radius.tex
~~~
