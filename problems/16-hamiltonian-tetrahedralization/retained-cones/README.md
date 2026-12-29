# Retaining tetrahedra at a prescribed opening of a four-connected triangulated sphere

[Paper](../retained-cones.pdf) · [Self-contained LaTeX](../retained-cones.tex)

Stack a vertex beyond a triangular facet and cone to the remaining triangles. This family has four-connected triangulated boundaries before stacking. For each integer $k\ge 2$, the minimum number of original cones lost over all vertex tetrahedralizations with a traversal is $2k$ with two prescribed contacts and $2k-4$ with free ends. A single mesh attains the marked bound for all three choices. The bounds hold across realizations of the given triangulation. Each minimum-loss mesh with $2d$ lost cells is reached by exactly $d!$ shortest exchange sequences, all given by reordering the same disjoint pairs. TOPP Problem 29 remains open in general.

The dual also gives a limitation of using two equal induced forests to choose the triangles to visit. In a subfamily every cycle misses at least $k$ vertices of one prescribed forest. That forest cannot consist entirely of geometrically blocked triangles. A degree-five site in each repeated part guarantees a free spoke, which permits the repairs.

## Running the checks

Use Python 3.10 or later with assertions enabled. From this folder run

```sh
python3 -B check.py
python3 -B example.py
```

Both checks use only the Python standard library and write no files.

- [check.py](check.py) uses the three lists of triangles in Table 1 and a rotation of the second list. It reconstructs all adjacencies, checks the two forests and enumerates the single and double passages of Lemma 2.1. In particular it tests 84 path pairs in $S$ and 207 single paths for each forbidden through passage in $B$. It checks the two sets of candidate omissions against every spoke at the designated sites. It assembles the cycles and paths on six complete spheres. The extra two-block test checks all 64 choices of flank omissions at each of three strip lengths.
- [example.py](example.py) imports the sphere constructor, builds exact integer coordinates at $k=3,r=1$, and checks the supporting planes, cone exchanges, boundary triangles and volumes. It checks all 56,883 pairs of cells in the marked and free meshes, and the four traversals. Enumeration of the local pair lists and row choices agrees with the counting recurrence. The three individual counts are 25,480, 23,080 and 23,080, with 22,956 common minimizers.

The passage enumeration is a finite part of the proof. The assembled examples test the gluing rules. The arguments about barriers, refilling components and arbitrary parameter values are in the paper.

## Data and provenance

Sites and triangle numbers start at zero. In a disk the rim sites are $0,1,2,3$ in cyclic order. The upper and lower left ports are 0 and 3, and the upper and lower right ports are 1 and 2. Lowercase hexadecimal digits in a triangle list denote sites. The program uses D for the rotated disk $B^\circ$.

The disk $S$ is a relabeled submap in one-based record 20,595 at order 48 in [Brendan McKay's plane graph tables](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). In the site's numbering obtained by the [catalogue rotation rule](../ladders/README.md), its boundary in our order is $(9,11,10,7)$ and its private sites are the old sites $0,1,2,3,4,5,6,8$ in that order. We used [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) in the search for the other disks. The checks do not require the tables, a graph generator or external downloads.
