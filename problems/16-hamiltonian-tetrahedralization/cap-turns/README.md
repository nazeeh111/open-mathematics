# Prescribed turns in matched subdivisions

This directory accompanies [the preprint](../cap-turns.pdf). The
[LaTeX source](../cap-turns.tex) contains its figures and bibliography.
All three checks below run locally with standard libraries. Start here.

## First failures

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror catalogue.cpp -o catalogue
./catalogue
```

Keep assertions enabled. The program independently generates the slot
alphabets of sizes 3, 8, 20 and 50. It computes each of the 64 parent
and spoke rules by exploring pairs of used contacts and rejecting
unmatched ends and interior circuits. It then minimizes the two cost
functions of Theorem 6.1, keeping profile subsets at no greater cost.
The second run saturates each cost before advancing because some
descendants have zero cost.

```text
Disk triangles, thresholds for losing 1, 2, 3 turns: 19 27 45
Even subdivisions, thresholds for losing 1, 2, 3 turns: 3 4 7
```

These minima concern an unchanged triangular opening in a matched
subdivision of a stacked sphere. The input size counts disk triangles
without the opening. In particular the 45-triangle disk closes to
a 25-vertex sphere whose boundary dual has no Hamiltonian cycle.
Its convex realizations still have Hamiltonian tetrahedralizations.

## Direct graph search and integer coordinates

```sh
python3 -B check.py
```

Use Python 3.10 or later with assertions enabled. This check has no
dependency on the profile search. It reads the three construction
lists of Table 2 and tests paths in the actual triangle graphs. It
checks all pairs in each example, all three paths with one end free
in the largest disk, and both ways to restore its three turns.

The same script constructs exact examples by integer arithmetic. The
26-vertex marked example stacks across the opening of the 25-vertex
sphere. Each turn is realized by a strict flip. The five 104-vertex
examples have zero through four quadrilaterals. The script checks the
supporting signs for the entire final hull, the cell and interface
counts, positive and total volumes, every prescribed adjacency, the
boundary of each target and all the claimed costs at the attaining
apex. Each local flip uses two tetrahedra meeting on a triangle. The
three proposed complementary tetrahedra must have positive volumes
summing to the input volume. This is the strict intersection test by
signed barycentric volumes. The omissions use only original cones.

For the 104-vertex examples the costs are 3 for a cycle, 1 for a path
and 0 for two disjoint paths. In this sentence cost means flips, lost
walls, off-apex cells or omissions. Lost original cells cost twice as
much. The proof of optimality for all apices and the construction at
arbitrary order are in Section 7. The finite script does not enumerate
all target tetrahedralizations or claim general position of these
particular integer coordinates.

## Lean 4

```sh
lean --trust=0 -j1 -s 64000 -DwarningAsError=true CapTurns.lean
```

Tested with Lean 4.19.0 and its bundled `Std`. No project or external
imports are needed. The 26 named statements all print that they do not
depend on any axioms. Each proof uses kernel reduction.

* Seven statements check entries of the composition tables for the
  deleted-pair exteriors and recursively split triangles.
* Nineteen statements check upper bounds on the possible parent
  profiles of the three examples. The three roots are `d6`, `d14`,
  and `d19`. For each record the boundary and spoke masks identify
  the local operation. Child names and the explicit relabeling lists
  give the inputs. Shared subexpressions occur just once.

These are finite checks of slot operations. The correspondence with
paths, the identification of the disk records, the structural and
geometric arguments and the C++ cost enumeration are outside Lean.
The Python calculation is a separate direct test of the witnesses.

## Rebuilding the article

Extract the one-file arXiv package in a fresh directory and run
`pdflatex -shell-restricted -halt-on-error -interaction=nonstopmode cap-turns.tex`
three times. The source has no external graphics, bibliography files,
or generated inputs. The verification build used a fixed source date
of 2026-12-28 UTC and compared direct and archive PDFs byte for byte.
