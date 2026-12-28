# Three-colored disks and edge stars

These are the exact checks for [Three-colored disks and the limits of star substitutions in Hamiltonian tetrahedralizations](../colored-stars.pdf). The [LaTeX source](../colored-stars.tex) contains the proofs, coordinates and figures.

## Reproduce the calculations

In this directory run

```sh
node --check verify.mjs
node verify.mjs
```

The program uses only the Node.js standard library. It was tested with Node.js 24.14.0. The data are in the source. The program reads no other files, accesses no network and writes its results to standard output. A failed assertion stops the run with a nonzero exit status.

## Read the output

The five rim sites are numbered cyclically. In a trace, digit `i` denotes the side from site `i` to site `i+1`. For example, `12/34` pairs ports 1 and 2 and pairs ports 3 and 4, leaving port 0 unused. A single cell or triangle can form an entire path.

- The 715 nonzero determinants concern the twelve sites and the apex together. The program checks both hulls, connectivity and common neighbors.
- On the four links at sites 3, 4, 6 and 11 the geometric test is compared with a separate search over oriented tetrahedron boundaries. The latter leaves 4, 4, 4 and 5 candidate lists. Every true filling occurs in the search. Its use for exclusion needs only that inclusion.
- The disk tests include all three chord cases. Type F has a chord from the singleton, type E has a chord cutting off the singleton and type C has no chord. The two small disks in Figure 1 have exactly 8 and 10 traces. The program checks their individual multiplicities, nine cap prescriptions and one chordless example.
- A coloring line reports the three replaced sites with their singleton positions. A fan count such as `432` means 4, 3 and 2 certified cycles for the respective turns at sites 0, 1 and 2 of the opening. The minimum is across the 27 words of disk types for that coloring. A missing turn indicates that the sufficient test found no certificate for it.
- For all 270 combinations of coloring and types the program counts compatible local pairings. It also independently enumerates full dual cycles in the 80 combinations using the two small disks in Figure 1. In coloring `012312302301` exactly five cycles lift with three fans. Replacing just the middle fan by the five-triangle disk gives exact counts `0, 5, 2`. These two choices attain the respective lower bounds of five cycles and two turns.
- The last checks cover the three original cone paths, the spine labels, and the first four incidence counts in the growing family. The first member has 88 sites plus an apex. The program verifies its 171 strict lower supports, all nine oriented copies and 2,441,626 nonzero determinants. The drawing checks compare the projected signs in Figure 3 and the interior insertions in Figure 4.

The proofs for arbitrary disk sizes and every positive integer `m` are in the paper. The obstructions concern substitutions retaining the indicated ports. All the original cones have spanning paths for each pair of opening contacts. The unrestricted existence problem remains open.
