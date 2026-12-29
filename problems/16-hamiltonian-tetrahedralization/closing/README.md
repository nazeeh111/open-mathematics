# Closing hexagonal strips

The [preprint](../closing-strips.pdf) and [LaTeX source](../closing-strips.tex)
give two bounds. A strip between arbitrary polygon caps admits every specified
turn for at least `2 min(3m, 92)` layers and circumference `m ≥ 6`. A turn in
either cap needs only `min(3m, 92)` layers. For fixed path covers at both ends,
the worst minimum length has order `h + k/h` with `2k` active contacts and `h`
vacancies on each rim, subject to the sign condition in Theorem 2.1.

These hypotheses are restrictions on a given boundary triangulation. The
general case of TOPP 29 and the single alternating layer between arbitrary
polygon caps remain unresolved here.

## Replay

Run the following commands from this directory with Python 3.10 or later.
All Python files use the standard library. Keep assertions enabled.

```sh
python3 -B check.py
python3 -B check_caps.py
python3 -B solid.py
```

- [strip.py](strip.py) constructs a closing with one reserved vacancy or with
  several. The result lists omitted horizontal links of each layer.
  [check.py](check.py) rebuilds the complete strip graph from the remaining
  links. It independently applies each reported pair of switches and verifies
  the resulting matching and circuit in all 41,064 cyclic triple tests. The
  full closings include both algorithms at width five and 320 fixed-seed
  samples.
- [caps.py](caps.py) implements the simultaneous contact motion and the
  balancing of leaf colors. [check_caps.py](check_caps.py) enumerates 5,355
  legal one-step movements with two vacancies. The checker walks the retained
  edges of every intermediate layer and recovers the matching at its other
  end. It also reconstructs 270 complete cycles with a prescribed cap turn,
  including a circumference of 257. For a complete cap, pass its triangle
  list along with the proposed cover to `circuit`. The checker obtains the
  rim owners and internal adjacencies directly from the triangles and follows
  the paths to recover the pairing. Seven negative tests exercise changes
  to these data, the switch order and the recorded movements. The positive
  tests use the stated sufficient cap length and one additional layer.
  Its cap families include fans, recursively bisected polygons,
  triangulations obtained by clipping either end of a chain, and random
  recursive splits.
- [solid.py](solid.py) reconstructs Example 9.2 on a solid with two hexagonal
  facets. Its integer coordinates are generated directly from the recurrence
  in the paper. It checks the support planes and their equality sets, all
  positive cell volumes, the total volume, the exact boundary and every
  consecutive pair of a traversal. For bases on distinct strict triangular
  facets the difference of normalized supports vanishes on their common face
  and is strict at every nonshared vertex. For a pair involving a polygonal facet
  the checker directly tests a separating linear functional on the rays.
  It verifies three pairs of end faces in a 463-cell mesh on 235 vertices and
  all six choices at a star in a 458-cell mesh on 234 vertices.

The fixed-seed test counts are reproducible. The mathematical statements
are proved in the paper. The checks do not exhaust all widths or end graphs.

## Lean 4

[StripClosing.lean](StripClosing.lean) uses only the Lean standard library.
The following command was tested with Lean 4.19.0.

```sh
lean -t0 -j1 -s 40000 -DwarningAsError=true StripClosing.lean
```

The file proves that at least one switch order works in each of the compressed
four- and six-end cases. It also checks the parity correction on a line of reservations,
the shifted pair argument excluding a premature circuit, the order of
intermediate positions, the prefix error inequality and the summation of
ear losses. The printed axiom lists are empty or contain only standard Lean
axioms. The reduction from an arbitrary circuit to the four- and six-end cases,
the global constructions, the geometric proofs and the Python programs are
outside that formalization.

## Source and attribution

The [submission package](../closing-strips-arxiv.tar.gz) contains a standalone
`amsart` file. The bibliography and every TikZ figure are in that file.
Compile it with three runs of `pdflatex -halt-on-error closing-strips.tex`.

Nazeeh Abdul-Hadi designed the research framework, selected the problem,
directed the investigation and specified the requirements for exact geometry,
verification and publication. OpenAI Codex developed the proofs, code,
Lean checks and manuscript and tested the constructions.
