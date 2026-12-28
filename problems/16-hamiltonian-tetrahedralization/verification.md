# Verification record for the illustrated papers

[Reader’s guide](guide.md) · [Full list of results](README.md) · [Formal proofs and limitations](lean/README.md)

The target is a tetrahedralization on the given vertices of each convex three-polytope. The examples below test theorem hypotheses, the limits of specific strategies and positive constructions. A failure at a chosen apex or with fixed end faces cannot establish a negative answer to [TOPP 29](https://topp.openproblem.net/p29).

## Rebuild a paper

Each archive contains exactly its paper’s single `.tex` file. The figures and bibliography are part of that source. Select the code link for the separate exact examples or finite computations.

For example, from this directory with TeX Live installed, the following builds the nonagon paper in a fresh directory. The fixed epoch makes the direct and archive builds comparable on the same installation.

~~~sh
out=$(mktemp -d)
tar -xzf nonagon-arxiv.tar.gz -C "$out"
cmp nonagon.tex "$out/nonagon.tex"
(
    set -e
    cd "$out"
    export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
    for pass in 1 2 3; do
        pdflatex -shell-restricted -interaction=nonstopmode -halt-on-error nonagon.tex
    done
)
~~~

For this release, each source and each extracted archive was built separately using pdfLaTeX in TeX Live 2026. Both builds gave identical PDF bytes on that installation. The final logs had no warnings, missing characters or overfull or underfull boxes. Font embedding was checked and each page was inspected after rendering. Other installations can change PDF bytes. The [SHA-256 list](illustrated.sha256) covers the 15 PDFs, sources, archives, their companion directories and the guide figures. From this directory run `shasum -a 256 -c illustrated.sha256`.

| Paper | Pages | Figures | Reproduction instructions |
| --- | ---: | ---: | --- |
| [blocked-triangles](blocked-triangles.pdf) | 22 | 4 | [rooted-polygons](rooted-polygons/) |
| [prescribed-corners](prescribed-corners.pdf) | 18 | 4 | [corner-pairs](corner-pairs/) |
| [two-apices](two-apices.pdf) | 15 | 4 | [twin-apex](twin-apex/) |
| [nonagon](nonagon.pdf) | 20 | 4 | [nine](nine/) |
| [long-strips](long-strips.pdf) | 18 | 6 | [strip-cycles](strip-cycles/) |
| [angular-fans](angular-fans.pdf) | 18 | 5 | [angular](angular/) |
| [convex-rings](convex-rings.pdf) | 13 | 4 | [ring-exchange](ring-exchange/) |
| [repair-radius](repair-radius.pdf) | 23 | 4 | [radius](radius/) |
| [contour-switches](contour-switches.pdf) | 20 | 6 | [contours](contours/) |
| [one-layer](one-layer.pdf) | 17 | 4 | [paired-rims](paired-rims/) |
| [saturated](saturated.pdf) | 20 | 4 | [saturated-sites](saturated-sites/) |
| [colored-stars](colored-stars.pdf) | 17 | 4 | [color-patches](color-patches/) |
| [zipper-cycles](zipper-cycles.pdf) | 12 | 4 | [zipper](zipper/) |
| [blocked-walls](blocked-walls.pdf) | 17 | 4 | [blocked-walls](blocked-walls/) |
| [corner-intervals](corner-intervals.pdf) | 22 | 6 | [fan-labels](fan-labels/) |
| **Total** | **272** | **67** | |

## Which computations enter a proof?

* **Nonagon.** The signed incidence proof is followed by a finite induction on boundary choices. The JavaScript and Python programs independently checked 493,968 combinations of core cases and target sets. The 54 small disks and the two integer polytopes are separate tests. The degree-eight result requires exactly six **consecutive** odd neighbors.
* **One triangular annulus.** The finite induction uses sets of matchings across five contacts. The programs check the closures, the sharp examples and the obstruction that can be repeated. The statement for arbitrary sizes uses the inductive argument in the paper.
* **Three-colored disks.** The icosahedron proof needs a finite check of the geometry, colorings and possible passages. The count covers 270 combinations of coloring and disk types. Missing entries in a sufficient test need not rule out the turn. The two sharp bounds use separate witnesses.
* **Blocked triangles and two apices.** The 24-site and eight-vertex counts concern specific inputs. The former checks all 21 feasible single exchanges. The latter checks 128 meshes and the obstruction within the seven allowed insertions. All 128 meshes have an unrestricted path. The unbounded constructions have written proofs.
* **Repair radii and contours.** The proofs use explicit finite starting configurations. The repair checks include a 395-vertex hull, both path orders, the two separate local repairs, and the certificates for the first possible radii. The two contour examples each use 107 vertices and 212 cells in the final order. One has three quadrilateral facets. The one-round lower bound is at the specified apex.
* **Long strips, convex rings, prescribed corners, angular fans and saturated projections.** The general arguments are mathematical proofs. The programs check particular hulls, orientations, transitions, counts and geometric replacements. For the long-strip examples the checker also rejected all 21 deliberately damaged inputs. The periodic fan inequalities have an explicit finite arithmetic verification in the paper.

* **Spanning polygons.** The constructive proof is independent of the sample size. The program tests 20,700 choices of turn, all eight remaining pivot choices and the example on 24 sites. It rejects an opening label outside the opening and disabled Python assertions.
* **Forced loss of walls.** The proof needs the two finite exclusions in Lemma 3.1. The matching check and a separate enumeration on the printed triangles agree. The program checks the 115-vertex example and the assembled examples on 241, 355 and 697 vertices. The repeated layers give the result at every size in the family.
* **Corner intervals.** The Hall bound and the interval formulas have general proofs. The tests include 12,647 cycles and more than four billion family checks. The fixed starting example for the lower bounds uses an explicit small graph. Exact coordinates and both flip orders were checked for $k=1,2,3,5$. The lower bounds on the family use the distance and adjacency argument in the paper.

## Review and limits

Separate Codex contexts reviewed fixed copies of the arguments and computations. The authoring and review contexts shared the project. This is internal review. The final checks reran the documented programs with assertions enabled on copies of the release inputs. They used integer or rational predicates for the geometric certificates. Where a construction varies coordinates to obtain an example, the resulting points are fixed before checking its mesh.

The [Lean 4 index](lean/README.md) distinguishes the verified geometry and combinatorics from the written proofs. No end-to-end formal proof of the unrestricted problem or of this whole collection is claimed. The [literature review](literature.md) reports the comparison with earlier results.
