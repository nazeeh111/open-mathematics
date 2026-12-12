# Prescribed boundary transitions and double caps

[Paper](../double-caps.pdf) · [LaTeX](../double-caps.tex) · [Standalone submission](../double-caps-arxiv.tar.gz) · [Formal coverage](../lean/README.md)

## What the construction gives

A boundary mark is a triangular facet required to be used as a terminal contact. Theorem 1.1 realizes **every even choice of marks** for convex three-polytopes with at least five vertices in general position. Exactly two faces per tetrahedron are selected, counting both internal transitions and marked boundary contacts. With no marks the selected dual edges partition the cells into cycles. With two marks there is one path between them and possibly cycles. The tetrahedralization can depend on the marks. The result keeps the original coordinates and adds no points.

The local double-cap theorem allows nonsimplicial core facets. At an edge $xy$ the only common neighbors must be its two facet tips. The remaining hull must be three-dimensional, no coplanar quadruple may contain either pole, and at least two core boundary triangles must be visible from both poles. Three fixed fillings of the shell then suffice for every outer marking, with free base contacts. All three can be needed. With two or three bases in total, an unmarked shell admits a traversal between two of them. An interior traversal ending at one of these extends.

Proposition 6.1 tests one cap with paths already fixed outside. One must carry their **pairing**, including a closed two-edge component when an exterior pair is also forced inside an ear. When testing a proposed assembly, count cycles lying wholly inside a piece before testing the graph of the remaining paired contacts. The general degree theorem does not bound the resulting number of cycles by two. This is the unresolved connectivity issue in applying the method to [TOPP 29](https://topp.openproblem.net/p29). The regular octahedron also shows why the arbitrary-marking assertion cannot be assumed for all realizations.

## Exact replay

Use Python 3.10 or later with assertions enabled. These checks use the standard library. From the problem directory run

```sh
python3 joint/check.py
python3 joint/construct.py joint/eight.json
python3 joint/construct.py hard-search/chronology14.json
python3 joint/construct.py hard-search/interval32.json
python3 joint/construct.py hard-instance/polytope.json
```

[construct.py](construct.py) accepts a JSON object with integer triples in `vertices` and an optional list of distinct zero-based triangular facets in `marks`. It checks general position and extremality before proceeding. With `--out output.json` it records tetrahedra, selected faces and deletion batches. The search tries single removals and the three double-cap alternatives, preferring choices that leave few completed circuits. It solves the five-point remainder directly. Its final audit uses strict support, opposite orientations on shared faces, exact boundary, coverage by normalized volume and the two-incidence condition. The preference for avoiding early closures is a heuristic. The terminal degree guarantee is the theorem. The search can be expensive for high-degree caps.

[check.py](check.py) independently selects subsets of interior and base faces in each quadrilateral template and tests acyclicity. The separate counts are $(51,46,51)$, $(48,64,48)$ and $(57,57,42)$, with union size 64 in every group. For the seven-point hull it also enumerates all fillings with the chosen pyramid triangulation fixed and verifies the five-cell cycle with normalized volume 450. For the regular octahedron the three polar fans all fail the two opposite marks.

On [the eight-point test](eight.json), each one-vertex cap fails the marking. The constructor uses a two-vertex step and gives three paths. Independently, the [oriented-boundary enumerator](../routing/verify.py) finds 128 whole-hull fillings with no fixed cells. For each of the two complementary markings, ten meshes admit the prescribed degrees. A single seven-cell mesh works for every exterior matching of either row. Its six peripheral cells form two three-vertex paths after the common cell is removed. The proof gives the pairing rule. The enumeration checks all fifteen pairings separately. It counts a mesh at most once per pairing.

## Connected instances

These are actual cyclic orders on the earlier integer inputs. Run the separate geometric verifier from the problem directory.

```sh
python3 hard-search/verify.py hard-search/chronology14.json joint/cycle14.json --cycle
python3 hard-search/verify.py hard-search/interval32.json joint/cycle32.json --cycle
python3 hard-search/verify.py hard-instance/polytope.json joint/cycle84.json --cycle
```

| Input | Tetrahedra | Pairwise intersection tests | Hull triangles | Closing adjacency |
| --- | ---: | ---: | ---: | --- |
| [14 vertices](cycle14.json) | 29 | 406 | 24 | verified |
| [32 vertices](cycle32.json) | 85 | 3,570 | 60 | verified |
| [84 vertices](cycle84.json) | 329 | 53,956 | 164 | verified |

The verifier reconstructs strict supporting planes and checks exact volumes, compatibility, coverage and the complete cell order, including the last-to-first step. It does not need the deletion record. The 84-point result concerns this integer realization. The earlier [157-cell cycle](../gluing/README.md) applies to every realization of the specified type. The new orders make no claim of minimality.

## Review and scope

Fresh-context Codex reviews tested the double-cap geometry, the separation and coloring steps, the matching criterion and the finite cases. The proofs specify when local acyclicity holds, distinguish it from global connectivity and count all six possible shared faces in the largest templates. The [Lean checks](../lean/README.md) cover the single-cap tree recurrence and the 192 positive quadrilateral witnesses. The general construction remains a written proof.

Nazeeh Abdul-Hadi selected the vertex-only problem, required exact replay and directed the investigation of gluing with marked contacts. OpenAI Codex developed and wrote the proofs, programs and manuscript.

## Rebuilding the manuscript

From the problem directory, use TeX Live with the AMS classes and TikZ installed.

```sh
set -e
dir=$(mktemp -d)
tar -xzf double-caps-arxiv.tar.gz -C "$dir"
cmp double-caps.tex "$dir/double-caps.tex"
(
    cd "$dir"
    export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1
    for pass in 1 2 3
    do
        pdflatex -shell-restricted -halt-on-error -interaction=nonstopmode double-caps.tex
    done
    pdfinfo double-caps.pdf
)
```

The package contains a single source with embedded references and figure. No verification software or local data files are needed to typeset it.
