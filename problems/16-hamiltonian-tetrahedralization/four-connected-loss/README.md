# Degree-four insertion and Hamiltonian tetrahedralizations of four-connected polytopes

[Paper](../four-connected-loss.pdf) · [LaTeX](../four-connected-loss.tex) · [arXiv source](../four-connected-loss-arxiv.tar.gz)

Adding one vertex $p$ of degree four covers two adjacent triangular facets of an old hull $Q$. Call them $F,G$ and write $ac$ for the common edge. Compare the new mesh with a specified old mesh. **Exterior loss** means the number of old tetrahedra missing from the new mesh, ignoring all tetrahedra containing $ac$. **Total loss** counts those as well.

Theorem 1.1 gives rational examples in general position. Both $Q$ and the enlarged hull $P$ have four-connected graphs. For $k\ge0$ and $b\ge3k+2$, the new hull has $18b+18+4k$ vertices. The following minima permit every mesh on the specified vertices. For the three old-hull rows, the contacts are required facets at endpoints of the traversal. With one specified contact, either $F$ or $G$ costs the amount shown.

| Requirement | Exterior loss | Total loss | Flips |
| --- | ---: | ---: | ---: |
| Old hull, free path | 0 | 0 | 0 |
| Old hull, one contact | $3k$ | $3k$ | $k$ |
| Old hull, both contacts | $6k$ | $6k$ | $2k$ |
| New hull, free path | $3k$ | $3k$ | $k$ |
| New hull, cycle | $6k$ | $6k$ | $2k$ |

All three minima in each row are attained at once, keeping every old cell on $ac$. Flips start at the given mesh of $Q$, or at the placing mesh after adding $p$. A cycle in $Q$ has minimum exterior loss between $6k+b$ and $6k+4b$. In particular when $k=0$ and $b$ grows, the single insertion reduces a linear minimum to zero.

The earlier [two-row insertion theorem](../fan-insertion.pdf) forced two exterior losses on four-connected examples. A [linear lower bound](../exterior-loss.pdf) used triangular sections. The new examples have no separating triangles. The proof deals with the cost from one mesh. Both hulls have explicit traversals, and [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Checks

Run with Python 3.10 or newer, assertions enabled, and Lean 4.19.0. Only the standard libraries are needed. No data files are created.

~~~sh
python3 -B construction.py
python3 -B checks.py
python3 -B small.py
lean --trust=0 -j1 -s 40000 -DwarningAsError=true FourConnectedLoss.lean
~~~

[geometry.py](geometry.py) represents the coordinates by finite arithmetic expressions. The chart divides a row $(A,C,h,t)$ by $A+C+h-t$. Choose a fresh parameter $N=256(1+B)^6$ in each instruction, where $B$ bounds the previous absolute integer entries. Use the analogous choice of $M$ after the temporary row for the exceptional instruction. The leading nonzero term determines every required determinant sign. Thus the program uses exact signs without writing large integers. The proof in Section 9 separately gives realizations with $O(\log n)$ bits per rational coordinate. It uses a different recurrence in the arms.

[construction.py](construction.py) generates all seven orders per example and checks every change of support and every signed flip. In Python, `Example(1)` has fields `Q0`, `QF`, `QG`, `QFG`, `P1`, `P2` and `QC` for the initial old path, the two single-contact old paths, the two-contact old path, the new path, the new cycle and the old cycle. Sites are labeled from zero with $a,c,p,r_0,\ldots,r_m$ first and other sites in construction order. Each tetrahedron is a sorted tuple of four labels. Read the list itself in traversal order.

[checks.py](checks.py) tests the geometry and cell incidences, the contacts and costs, the empty angular sectors, the block stars and each transverse crossing used in the cut analysis. This uses exact signs throughout. The largest example can take a few minutes.

| $k$ | $b$ | Sites in $P$ | Old path cells | New path cells | New cycle cells | Old cycle cells | Transverse tests |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 54 | 97 | 99 | 99 | 99 | 5,944 |
| 1 | 5 | 112 | 210 | 211 | 210 | 213 | 64,622 |
| 2 | 8 | 170 | 323 | 323 | 321 | 327 | 240,536 |

[small.py](small.py) tests all 4,096 selections of edges in the eight-cell patch with three contacts. For the isolated two-face arm, it enumerates the 6 meshes on six sites and 135 on eight sites. Of these, 3 and 42 admit a traversal with both requested contacts. The minimum losses are 3 and 6. A second check keeps a quadrilateral facet on a square pyramid. In addition to the ordinary arm construction it checks the small-coordinate recurrence for 4, 16, 64 and 128 steps without a general-position displacement.

[FourConnectedLoss.lean](FourConnectedLoss.lean) checks the local degree equations, cut parity implications, the synchronized-crossing argument along a list, and two counting deductions. The eight declarations use only propositional extensionality, quotient soundness and classical choice, with no placeholders or added axioms. The equations for these lemmas are obtained in the written proof. Geometric validity and the reduction from arbitrary target meshes to those equations remain outside the Lean file.
