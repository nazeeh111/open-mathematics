# Three quadrilateral facets of a triangular prism under perturbation

All eight choices of nearby boundary diagonals occur. In each choice the six limiting tetrahedralizations correspond bijectively to the six nearby ones: retain the old tetrahedra and add precisely the flat-limit tetrahedron on each side whose chosen diagonal disagrees with the old one. For the cyclic choices every filling needs at least one such tetrahedron. The Hamiltonian *cycle* property disappears at the limit across every chamber: each chamber has three fillings with a dual Hamiltonian cycle, whereas none of the limiting prism's six fillings does. All six fillings have dual Hamiltonian paths both before and after specialization.

## Coordinates and census

Use $a=(0,0,0)$, $b=(10,0,0)$, $c=(0,10,0)$ and the vertices $A,B,C$ directly above them at height 10. The three side quadruples $abAB,bcBC,caCA$ are the only coplanar quadruples. Hold the bottom fixed. Add $t(u,0,0)$ to $A$, $t(-s,s,0)$ to $B$ and $t(0,r,0)$ to $C$, with $0<t\le1$. Each parameter triple gives integer displacements at $t=1$ and arbitrarily small displacements as $t$ tends to zero.

Read the sides in order $ab,bc,ca$. On a directed side $ij$, write bit 1 for diagonal $iJ$ and 0 for $jI$. Thus 111 and 000 orient the three sides cyclically. The histogram gives the number of nearby fillings with each possible sliver count. The final columns count fillings whose dual contains the stated path or cycle.

| Diagonal bits | $(s,r,u)$ | 0 slivers | 1 | 2 | 3 | Hamiltonian path | Hamiltonian cycle |
|---|---|---:|---:|---:|---:|---:|---:|
| 000 | $(1,-1,1)$ | 0 | 3 | 3 | 0 | 6 | 3 |
| 001 | $(1,-1,-1)$ | 1 | 2 | 2 | 1 | 6 | 3 |
| 010 | $(1,1,1)$ | 1 | 2 | 2 | 1 | 6 | 3 |
| 011 | $(1,1,-1)$ | 1 | 2 | 2 | 1 | 6 | 3 |
| 100 | $(-1,-1,1)$ | 1 | 2 | 2 | 1 | 6 | 3 |
| 101 | $(-1,-1,-1)$ | 1 | 2 | 2 | 1 | 6 | 3 |
| 110 | $(-1,1,1)$ | 1 | 2 | 2 | 1 | 6 | 3 |
| 111 | $(-1,1,-1)$ | 0 | 3 | 3 | 0 | 6 | 3 |

At zero all six fillings have exactly three cells, with the dual a three-vertex path. The boundary diagonal triples are exactly the six noncyclic bit strings, one per filling. At a nearby input the sliver count is the Hamming distance from its chosen bit string to the bit string of the limiting filling.

## Exact test and scope

Run `python3 verify.py` here without optimization flags. The standard-library script enumerates all vertex tetrahedralizations of the unperturbed rational configuration and of each integer endpoint. It extracts each diagonal from the intersection of the two boundary triangles supported on that side's four labels. For each old filling and target chamber it retains the old cells and adds the entire four-label set for every mismatched side. It checks equality between this predicted family and the independently enumerated family of all nearby fillings, including the actual tetrahedron labels. The old fillings can be recovered by deleting just the side quadruples. All cell permutations are eligible in the Hamiltonian tests. [Exact enumerator and its completeness proof](../../obstruction/README.md)

To check the whole interval, an orientation determinant on any four labels has degree at most two in $t$. All movement vectors are horizontal, so the degree-three determinant of velocity differences vanishes. For a determinant $p$ the quadratic Bernstein coefficients on $[0,1]$ are $p(0)$, $(4p(1/2)-p(0)-p(1))/2$, and $p(1)$. The checker verifies that the latter two are nonzero of the same sign and the first is either zero or of that sign. Consequently all determinants have the same nonzero signs for $0<t\le1$. In general position, all five-label signed circuits follow from the alternating four-point determinants. Thus tetrahedron feasibility, compatibility and boundary incidence are constant along each interval.

More generally, for all sufficiently small generic perturbations of this labeled prism, the original nonzero determinant signs persist by continuity. The three remaining signs are determined by which diagonal appears on each side: the other two vertices remain strictly on the interior side of every triple of the four in question, and the signed position of the fourth vertex distinguishes the two possible pairs of supporting triangles. Since the eight rows realize all sign choices, they cover these nearby generic perturbations as well.
