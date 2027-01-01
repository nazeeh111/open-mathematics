# Changing centers at four-cycle cuts

The [paper](../changing-centers.pdf) proves a sufficient condition for
a vertex-only Hamiltonian tetrahedralization, allowing a different
center in each final piece. A quadrangular opening may even remove
the virtual site used as its center. The theorem does not settle
unrestricted TOPP 29.

[Source](../changing-centers.tex) · [arXiv package](../changing-centers-arxiv.tar.gz) · [Lean scope](LEAN.md)

## Reproduce the finite checks

Run the following commands here with Python 3.10 or newer. They need
only the standard library. Keep assertions enabled.

~~~sh
python3 -B check.py
python3 -B examples.py
~~~

The files read no external tables. In check.py the strings 0123 and
0213 represent, respectively, two paths joining 01 and 23, or 02 and
13. The matching is evaluated in the local port numbering of the
paper. Every occurrence of an internal label must be paired across
its interface. The verifier traces from the exterior ports and rejects
any circuit left inside.

The ordinary branch tests include 4 splits, 32 four-port closings and
362 triangular products. The fifth-port calculation with a central
quadrangle processes all 11,914 admissible inputs. It gives all twenty
requests on 11,911 inputs, nineteen on two and thirteen on one. The
reduced check uses 3,050 of these inputs.

The openings are checked as follows.

| Opening sides | Green corners | Tests |
| ---: | ---: | ---: |
| 3 | 0 | 4,816 |
| 3 | 1 | 82 |
| 4 | 0 | 20,882 |
| 4 | 1 | 3,051 |
| 4 | 2 | 89 |

Circular cases group two consecutive stations by their resulting
table, the truth values used by later exclusions and their total
weight capped at four. One square-antiprism word misses the two
opposite contacts when its other virtual site is represented by
four ordinary triangles. Using the full table there serves all
requests. The last test proves this as part of its calculation for
every opening whose own virtual site is a center.

For that last test the lists of minimal profiles close after eleven
passes, counting the final unchanged pass. They have sizes 1, 1, 9
and 168 for zero through three internal markers. All 532 ways to close
a retained profile with four markers have all eight requests.

The example program also checks the square antiprism directly and
constructs twelve-piece chains from Section 7.

| Quadrangles in each large piece | Vertices | Distance between extreme poles |
| ---: | ---: | ---: |
| 3 | 174 | 23 |
| 4 | 234 | 33 |
| 7 | 414 | 44 |
| 12 | 714 | 44 |

These are graph checks. The all-size construction and the geometric
lift on the given polytope are proved in the paper.

## Lean and PDF

~~~sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true ChangingCenters.lean
~~~

Lean 4.19.0 and its bundled standard library suffice. The file verifies
the positive inclusions for the five-port step with a central
quadrangle, using all eleven records. It does not prove the complete
geometric theorem. See [LEAN.md](LEAN.md) for the precise statements.

The arXiv archive contains only changing-centers.tex. Its figures
are drawn in TikZ and its references are included in the source.
After extracting the archive in a clean directory, run the command
below three times.

~~~sh
pdflatex -shell-restricted -halt-on-error -interaction=nonstopmode changing-centers.tex
~~~

The direct and archive verification builds used the same fixed epoch
of 2026-12-28 UTC.
