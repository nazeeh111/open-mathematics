# Binary avoidability of ABCDADC.CDADCBA

> **Status for citation (2026-12-16).** Ochem and Rosenfeld (EJC 2021) exhibited a ternary word avoiding the formula ABCDADC.CDADCBA and suggested that two letters suffice. We give an explicit infinite binary morphic word, a binary image of their five-letter source, that avoids the formula, which shows that its avoidability index is 2. The proof is a computer-assisted finite descent in the style of Cassaigne's inverse-morphism method, replayed by two implementations, both written by the author. Lean 4 checks supporting lemmas only, not the full theorem. We have moderate to high confidence in the result. This is an unrefereed preprint.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/02-formula-avoidability) · Paper: [paper.pdf](paper.pdf) (blob `d8af584`) · [C++ replay](checker/README.md) · [Lean scope](lean/README.md) · [How to cite](#cite)


**The avoidability index is 2.** Let `b₅` be the infinite word obtained by iterating the following source morphism on 0. Reading its letters through the binary morphism in the last row gives an infinite avoiding word.

| Letter | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| Source morphism | 01 | 23 | 4 | 21 | 0 |
| Binary morphism | 0000 | 1011 | 0011 | 1101 | 10 |

For nonempty binary words `a,b,c,d`, put `m = c d a d c`. An occurrence requires both `a b m` and `m b a` as factors, with the same four images and independent positions. The paper proves that any occurrence in the displayed word induces a smaller realized state in a finite graph. The graph closes with no satisfied terminal state. A unary word contains both fragments when every variable maps to its single letter.

[Paper (PDF)](paper.pdf) · [Single-file LaTeX source](paper.tex) · [Prior-work search](STATUS.md) · [Portfolio entry](https://nazeeh111.github.io/research/binary-formula-avoidability/)

## Reproduce the proof

From this directory, run the C++ replay. It requires a C++17 compiler, gzip and shasum.

```sh
./checker/replay.sh
```

The replay checks the certificate hashes, exercises a known occurrence and the state-limit exit, regenerates the graph and compares the sorted state file byte for byte. Both implementations enumerate factors of the infinite word and allow unbounded image lengths.

| Computation | Closed states | Evidence |
|---|---:|---|
| C++ with endpoint constraints | 770,181 | [Checker, replay and archive](checker/README.md) |
| C++ without endpoint pruning | 8,603,060 | [Run and digest](checker/independent.log) |
| Python with shared literal-context checks | 452,836 | [Algorithm and replay](candidates/README.md) · [Compressed states](candidates/pruned-1.cert.gz) |

For the Python replay, generate a state file in a local working directory and compare it to the archive.

```sh
mkdir -p .replay
python3 candidates/descent.py 1 --prune --certificate .replay/python-states.txt
gzip -dc candidates/pruned-1.cert.gz | cmp - .replay/python-states.txt
```

The two implementations use different descriptions of the complete factor language, different orders for the inverse-morphism search and different context tests. The mathematical proof explains why the operations preserve a smaller realization whenever the current state is realized. To build the manuscript, run `tectonic paper.tex` or run `pdflatex paper.tex` twice. The bibliography is included in the source.

## Formal verification and additional results

Lean 4.19.0 verifies the exact definition with one shared substitution, both morphic limit presentations, factor-cover and descent lemmas, and the universal length-50 obstruction below. The transition enumeration and graph closure for the infinite theorem are checked by Python and C++. The missing formal step is a kernel-checked instantiation of descent for the concrete cut profiles, decoded successors and state set. [Lean modules and axiom audit](lean/README.md)

- Every binary avoiding word of length 50 contains 000 or 111. A length-49 word certifies sharpness. [Enumeration and witness](repetition/README.md)
- The second coding `(0000,1101,1100,01,1011)` gives the reverse factor language and also avoids the formula. [Reflection proof](factors/mirror.md)
- Direct finite checks cover all factors through fragment length 256 in each infinite word. Separate computations check a length-256 finite avoiding word and exclude bounded families of pure binary morphisms. [Full factor cover](factors/README.md) · [Finite binary search](obstruction/README.md) · [Pure morphism search](pure/README.md)

Lean 4 verified supporting lemmas and the length-50 obstruction; the main theorem’s finite-state computation was checked separately in Python and C++.

The five-letter source and the prior ternary bound come from Ochem and Rosenfeld. The proof adapts Cassaigne's desubstitution method. Related work of Tyler B. Hughes uses the same source for a different formula. Full references appear in the [paper](paper.pdf).

## Cite

```bibtex
@misc{AbdulHadi2026FormulaAvoidability,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Binary avoidability of ABCDADC.CDADCBA},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/02-formula-avoidability},
  note         = {Software Heritage: swh:1:dir:c969e3ce74dfd599c772a4d315b603c4691dad23;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/02-formula-avoidability/}
}
```
