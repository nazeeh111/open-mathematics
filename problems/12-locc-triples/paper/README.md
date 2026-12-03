# Manuscript source and checked PDF

`main.tex` is a standalone LaTeX source, including the bibliography and all proof sections. `main.pdf` is its compiled 11-page version. No external TeX inputs, bibliography database, shell escape, or generated mathematical data are needed to compile it.

From this directory:

```sh
tectonic --keep-logs main.tex
```

The standard `article`, `geometry`, `amsmath`, `amssymb`, `amsthm`, and `hyperref` packages are used. Ordinary LaTeX installations can also compile the source with `pdflatex` twice.

The theorem gives at most three classical messages for one party to learn the label; reporting the final label to the other party costs at most one further message. It concerns one copy of three orthogonal maximally entangled states on two ququarts and no extra shared entanglement. The manuscript makes no universal three-message lower-bound claim.

## Verification on December 3, 2026

- Tectonic compiled the final source with no warnings, undefined references, or overfull/underfull boxes.
- All eleven rendered PDF pages were visually inspected, including the long score identities, density specialization, provenance statement, and references. Title and author PDF metadata were checked.
- `python3 ../check_node_traces.py` passed the exact rational checks for all three simple relative spectra and both required nonzero skew compressions.
- `../replay_node_protocol.py`, run with NumPy, replayed eight communication transcripts. Its maximum absolute probability error was `1.22e-15`; this is a numerical cross-check, not an exact proof premise.
- The paper names [NodeWinding](../lean/mathlib/NodeWinding.lean), [NodeScore](../lean/mathlib/NodeScore.lean), [SpinCrossing](../lean/mathlib/SpinCrossing.lean), and [SpinSchur](../lean/mathlib/SpinSchur.lean) for selected algebraic identities. [ClosedSuccess](../lean/mathlib/ClosedSuccess.lean) formalizes compact-parameter exact-success closedness and its dense-to-all implication. [QuquartTree](../lean/mathlib/QuquartTree.lean) formalizes the concrete four-dimensional Kraus tree with message arities 4/2/2 and terminal three-label readout: entry boundedness, compactness, exact-success closedness in either initiating direction, and extension from a dense successful family. Both new modules passed the pinned Lean checks with only standard mathlib axioms. The geometric constructions and dense-family coverage/success remain written proofs; the entire theorem is not claimed to be formalized.

The manuscript includes contribution-first provenance under the title and a fuller AI disclosure at the end. The official [arXiv moderation policy](https://info.arxiv.org/help/moderation/index.html#policy-for-authors-use-of-generative-ai-language-tools) was checked: significant generative-AI use must be reported, AI tools cannot be listed as authors, and human authors take responsibility for the contents. Primary pages for Nathanson, Xiong et al. (April 2026 revision), Lim, Walgate et al., and Donaldson's lecture notes were consulted for the reference scopes.

This is a manuscript artifact for human review and adoption. It has not been submitted to arXiv or a journal, and no peer review is claimed.
