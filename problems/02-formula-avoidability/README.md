# Binary avoidability of ABCDADC.CDADCBA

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

**Research contributions and AI use.** Nazeeh Abdul-Hadi developed the autonomous research framework used in this study. He selected the open problem, set the proof and reproducibility standards, and directed the investigation. Within that framework, OpenAI Codex carried out the computational search, developed the proof and its implementations, produced the Lean formalization, and drafted the manuscript. Lean 4 verified supporting lemmas and the length-50 obstruction; the main theorem’s finite-state computation was checked separately in Python and C++.

The five-letter source and the prior ternary bound come from Ochem and Rosenfeld. The proof adapts Cassaigne's desubstitution method. Related work of Tyler B. Hughes uses the same source for a different formula. Full references and the AI-use disclosure appear in the [paper](paper.pdf).
