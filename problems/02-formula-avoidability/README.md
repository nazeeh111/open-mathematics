# Binary avoidability of ABCDADC.CDADCBA

**The avoidability index is two.** Ochem and Rosenfeld gave a ternary
avoiding word and suggested that the same formula is avoidable on two
letters. The binary construction below uses their five-letter fixed point.

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Source package](paper-source.tar.gz) · [Verification](verification.md) · [Lean guide](lean/README.md) · [Library replay](library-check/README.md) · [Literature](STATUS.md)

To build the manuscript, run `tectonic paper.tex` or run
`pdflatex paper.tex` twice. The source includes the bibliography.

## The construction

Start with 0 and iterate the first row to obtain the infinite word
$b_5$. Read its letters using the second row.

| Letter | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| Source $f$ | 01 | 23 | 4 | 21 | 0 |
| Binary code $h$ | 0000 | 1011 | 0011 | 1101 | 10 |

For nonempty words $a,b,c,d$, put $m=cdadc$. An occurrence requires
both $abm$ and $mba$ as factors with **the same four images**. The
positions may be unrelated or may overlap. Reversing the order of
variable names leaves the word substituted for each variable intact.

The word $h(b_5)$ has no such occurrence. Every infinite unary word has one,
since all variables may be sent to the unique letter. The
[original question](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p4/pdf/#page=14)
is the second item of Theorem 25 and the paragraph immediately above it.

## Why the finite check covers an infinite word

Choose a witness with $|a|$ minimal at a finite stage. A common first or
last letter of $a$ and $c$ can be moved across both neighboring variables
unless one of those words is a singleton. This gives six initial cases.
Each copy of a long image has the same interior of complete code blocks.
Keeping the two endpoint blocks on the adjacent strips lets us project
all copies to one shared parent assignment. A projected square reduces
to the single pattern AA. Common literal context can be absorbed back
into a variable.

The marked descent uses 2,873 source states. The single square problem
uses 77 of them. The initial binary descent reaches 577 additional states
directly, and continuing the source descent adds 2,219 more. Each
realization at a positive source stage would give one at the preceding
stage. All states are excluded at stage zero.

## Formal proof

[The Lean theorem](lean/IndexTwo.lean) establishes the exact index for
all finite alphabet sizes. It gives the concrete avoiding word on two
letters and excludes the unary alphabet. Its transitive axiom check and
fresh kernel replay passed using Lean 4.19.0 and the standard library.

```sh
cd lean
python3 -B rebuild.py
sh check-index.sh
```

Regeneration uses Python 3.10 or later. The proof can be checked directly
from the included Lean files with `sh check-index.sh`. The finite
reductions run sequentially and can take hours. For a parallel replay of
the two independent families, use `sh check-index.sh paired`.
The [build transcript](lean/verification.txt) records the replay and
the four axiom checks before and after it. The [verification record](verification.md)
explains the statement, case counts, assumptions and controls.

## Other checks

Run `python3 -B check_marked.py` for a separate finite check by direct
substring search. It reconstructs all 7,233 successful descriptor
assignments and checks 12,300 combinations of readings against the
packed transition data.

The earlier proof uses a different graph and descends in the total
length of live variable images. The author's C++ and Python programs
use different factor dictionaries and pruning rules. Rebuild the main
certificate with
`./checker/replay.sh`. A C++17 compiler, gzip and shasum are required.
The script checks a known occurrence, exercises the state limit and
compares the regenerated graph byte for byte with the archive.

| Enumeration | Closed states | Source and recorded evidence |
|---|---:|---|
| C++ with endpoint checks | 770,181 | [Replay and archive](checker/README.md) |
| C++ without endpoint checks | 8,603,060 | [Recorded run](checker/independent.log) |
| Python with shared context checks | 452,836 | [Implementation](candidates/README.md) · [Compressed states](candidates/pruned-1.cert.gz) |

Reproduce the archived Python graph with the following commands.

```sh
mkdir -p .replay
python3 candidates/descent.py 1 --prune --certificate .replay/python-states.txt
gzip -dc candidates/pruned-1.cert.gz | cmp - .replay/python-states.txt
```

## Additional results

- A binary avoiding word of length 50 must contain 000 or 111. The
  [Lean guide](lean/README.md) includes the auxiliary certificate and
  the sharp length-49 example. Run `python3 -B check_tree.py` to check
  every leaf and test all four surviving words of length 49 by direct search.
- The coding `(0000,1101,1100,01,1011)` gives the reflected factor
  language and the same avoidance property. See the [reflection
  proof](factors/mirror.md).
- Separate finite checks concern the [factor cover through length
  256](factors/README.md), [finite binary search](obstruction/README.md)
  and [bounded families of pure morphisms](pure/README.md).

## Cite

This is an unrefereed preprint. Cite the revision used. The
[29 November manuscript](https://github.com/nazeeh111/open-mathematics/blob/28d96ef6f19eb8744ddcccecadd80b7d54e953aa/problems/02-formula-avoidability/paper.tex)
and [Hexagon v1](https://hexagonmath.org/2612.04886v1) give the earlier
graph argument. The present revision adds the marked descent and its
complete Lean proof. See the [version history](STATUS.md#version-history)
for the earlier verification scope and archive identifiers.

```bibtex
@misc{AbdulHadi2026FormulaAvoidability,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Binary avoidability of {ABCDADC.CDADCBA}},
  year         = {2026},
  howpublished = {Unrefereed preprint, Open Mathematics, problem 02},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/main/problems/02-formula-avoidability}
}
```
