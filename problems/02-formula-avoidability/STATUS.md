# Problem and literature

## Published question

Ochem and Rosenfeld define occurrence using a single non-erasing
morphism for all fragments. The factors need not be at the same
position. Their Theorem 25(2) gives the ternary witness obtained from
`0 → 01, 1 → 2, 2 → 20`. Immediately before Theorem 25 they suggest
that the three listed formulas may be binary-avoidable. This entry
addresses the second item, `ABCDADC.CDADCBA`.
[Paper, §1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p4/pdf/#page=1) ·
[Theorem 25](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p4/pdf/#page=14) ·
[DOI](https://doi.org/10.37236/9593)

The associated palindrome is `ABCDADCECDADCBA`. Removing the isolated
middle E produces the two fragments. The recurrent-word argument of
§1 gives equality of their avoidability indices. The direct target
here and in the Lean definitions is the formula.

## Related results

The construction uses the five-letter morphism of Ochem and Rosenfeld
and the binary coding given here. Its descent follows the inverse-morphism
strategy of [Cassaigne](https://dblp.org/rec/conf/ifip/Cassaigne94).
Hughes uses the same source with a different coding to exclude a
family of ten fragments of the form XYX. That problem has a different
occurrence condition. See the [transitive-tournament report](https://mathdiscoveries.org/results/transitive-tournament-five)
and [paper, edition 4](https://mathdiscoveries.org/static/papers/transitive-tournament-five/2026-12-13-v4/transitive-tournament-five-2026-12-13-v4-paper-ams.pdf).
The [sixth edition](https://mathdiscoveries.org/static/papers/transitive-tournament-five/2026-12-21-v6/transitive-tournament-five-2026-12-21-v6-paper.pdf),
posted 21 December 2026, uses the same tournament coding.
Its ten XYX fragments differ from the two fragments studied here.

## Status of the search

The original search of 29 November 2026 included the formula, the
palindrome, the theorem number and the authors, [Ochem's publication
list](https://www.lirmm.fr/~ochem/publi.htm) and the
[Math Discoveries corpus](https://mathdiscoveries.org/corpus).
A new check on 17 December 2026 compared the exact primary statement
and searched the two fragment strings, palindrome spelling, binary
avoidability and Lean results. It located no earlier published binary
resolution of this item. This is a search result with the usual
limitations of indexing and notation. No priority claim follows from it.

[Ochem’s December preprint](https://arxiv.org/abs/2612.26006) constructs a
formula for each prescribed index $q \ge 2$, and a search of its text on
20 December 2026 found neither `ABCDADC` nor `CDADCBA`.

The 26 December 2026 search for the formula, palindrome and binary
avoidability found the author's earlier preprint below. No separate
published resolution was located in that search.

## Version history

The [29 November manuscript](https://github.com/nazeeh111/open-mathematics/blob/28d96ef6f19eb8744ddcccecadd80b7d54e953aa/problems/02-formula-avoidability/paper.tex)
describes the original graph proof. The
[16 December verification files](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/02-formula-avoidability)
are identified by the Software Heritage directory
`swh:1:dir:c969e3ce74dfd599c772a4d315b603c4691dad23`.

[Hexagon 2612.04886v1](https://hexagonmath.org/2612.04886v1), dated
20 December, cites the [repository snapshot](https://github.com/nazeeh111/open-mathematics/tree/f90499249889b310a3d439e199dad07fa8576dc8/problems/02-formula-avoidability)
and lists [Zenodo DOI 10.5281/zenodo.25297595](https://doi.org/10.5281/zenodo.25297595).
The [verification paragraph on page 4](https://hexagonmath.org/pdf/2612.04886v1#page=4)
describes Lean proofs of supporting statements and the length-50
obstruction. The main finite graph was checked in C++ and Python.
The present revision also proves the infinite binary result in Lean
using a separate descent on marked words.

The manuscript is unrefereed. The [verification record](verification.md#contributions)
describes the contributions of Nazeeh Abdul-Hadi and OpenAI Codex.
The edition prepared for arXiv also contains a research-tools disclosure. [arXiv moderation guidance](https://info.arxiv.org/help/moderation/index.html)
