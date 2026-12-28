# Three paths through an even nonagon

[Read the paper](../nonagon.pdf) · [LaTeX source](../nonagon.tex)

Theorem 1.1 covers the weak dual of an even triangulated disk with nine
boundary sites by three disjoint paths. Each path has two consecutive
boundary sides as contacts. The six contacts can be chosen so every
three consecutive sides include at least one. The paper also gives a
disk where one prescribed choice of six contacts fails.

The geometric application is conditional. In degree eight it requires
exactly six odd-degree neighbors consecutive in the link. In degree
nine it requires all nine neighbors to have odd degree. See Theorem 1.4
for the nonneighbor and facet conditions. The general problem remains open.

## Run the checks

Run these commands from this directory. All computations use only the
standard libraries of Node.js and Python 3.11 or later. The versions
tested were Node.js 24.14.0, Python 3.14.7 and TeX Live 2026.

```sh
node check.mjs
python3 audit.py
python3 hulls.py
python3 hulls.py --replay
```

The first command checks the entire finite step in Section 6. The
second repeats that step by a different implementation and tests
explicit disks. Neither reads a list of precomputed answers. The last
two commands check the integer examples. No command above writes data.
A failed check exits with an error.

## Follow one restoration sequence

```sh
node check.mjs --trace 0478321
```

This reproduces Example 6.2 after the full check. The digits give the
positions of the restored quadrilaterals in the order of restoration.
Any nonempty string of digits 0 through 8 is allowed. The trace concerns
the chordless core in Proposition 5.3. It finds a rotation that works
for both outcomes and prints a sequence of states for each.

Sides and sites start at zero. Side `i` runs from site `i` to its next
counterclockwise neighbor. Read `014578` in pairs as `01`, `45`, `78`.
At the first restoration in the example, positions 8 and 0 are used
by different paths. Joining them connects their former mates 7 and 1,
and the new outer positions form their own pair. The resulting state
is `081745`. Each column of Example 6.2 is one complete state.

## What the finite check proves

There are 420 noncrossing states, of which 30 pair consecutive sides.
Nine of those leave a block of three consecutive sides unused. The
remaining **21** are the targets.

1. The checker builds the nine local relations and applies their
   preimages to the targets. Keeping only inclusion-minimal sets gives
   successive family sizes of 10, 55, 202, 553, 1,165, 1,828, 2,008
   and 2,008. It then checks the starting inclusion and every one
   of the 18,072 preimage inclusions in equation (2).
2. For each of 246 core cases and each of the 2,008 sets, some request
   works for every possible response. For instance, a cover on the
   second hexagon in Section 3 may use either cut. The checker requires
   a successful continuation on the first hexagon for both outcomes.
3. The sign test ranges over all first assignments allowed by the
   boundary groups, including those whose rim images overlap the
   second image. Before testing omitted sides at ears, 567 boundary
   prescriptions pass and have some disjoint choice of rim images.
   The four nonempty tip patterns have 17, 17, 21 and 12 ordinary
   choices of four marks. With a single tip, two rotations of
   Proposition 5.3 cover the eight sets missed by the ordinary choices.

| Core case | Cases | Acceptance checks |
| --- | ---: | ---: |
| Chord across four sides | 90 | 180,720 |
| Interior two-edge cut | 144 | 289,152 |
| Meeting chords | 7 | 14,056 |
| Chordless core after the cuts | 1 | 2,008 |
| Other cores with ears | 4 | 8,032 |
| **Total** | **246** | **493,968** |

The induction in Section 2 handles arbitrarily many restorations.
The finite calculation imposes no bound on the number of interior sites.

## Independent implementation and examples

`audit.py` traces glued paths to obtain the local relations. It searches
using rotations and reflections, checks all labeled preimages and builds
hexagon states from their middle polygons. It verifies the sign test
using the pairings of the symmetric difference of the two rim images.

The script checks the cover in Figure 1 and the fixed-contact obstruction
in Example 1.2. It also verifies the balanced octagon in Section 7.3.
That example has six odd neighbors in two blocks. Its reduction leads
to twelve sides.

For a separate comparison the script enumerates every even triangulation
of the nine-cycle without interior sites and adds the layers and ears
described in Section 7.2. It finds 9,525 states across 54 labeled disks.
Choosing unused sides independently of the incidence assignments
confirms 5,933 predictions. This sample is separate from the finite proof.

## Integer hulls

`hulls.json` contains two records. Read them with arbitrary-precision
integers. Each record stores the number of layers, integer triples in
`points`, triangular facets in dual cycle order in `cycle`, and the
neighbors of the last point in cyclic order in `rim`. The field `pull`
names the pulling site and `cells` lists tetrahedra in path order. All
indices start at zero.

`hulls.py` checks strict supporting planes, the facet count and pattern,
the actual link order and parity, every transition in the cycle, the
pulling interval and all cones. It checks nonzero determinants, the
volume sum and full triangular face adjacency. The last-point argument
in Section 7 proves conformity for these pulls. The two hulls each have
46 vertices, 88 facets and 83 tetrahedra. Pulling sites are 2 and 3.

The nonagon cycle in the file has a run of five fan triangles. The checker
also toggles the edges of the walk in Section 7.1, giving a second cycle
on the same hull. Its three disk paths pair sides 01, 23 and 56. Its longest
fan run is four. Both traversals use exactly the same set of tetrahedra.

The `--replay` option reconstructs both records and compares with the
supplied JSON without writing it. The separate `--write` option replaces
`hulls.json` with the verified reconstructions.

## Rebuild the paper

The single source file includes the figures and bibliography. From
the parent directory, run the command below three times.

```sh
pdflatex -shell-restricted -halt-on-error -interaction=nonstopmode nonagon.tex
```
