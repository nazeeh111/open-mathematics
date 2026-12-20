# Three classical messages suffice

[The paper](main.pdf) gives a direct construction with either party initiating, at most three classical messages, one copy and no extra shared entanglement. The final receiver learns the label. One further announcement suffices to inform the other party.

The [source archive](paper-source.tar.gz) contains the standalone [LaTeX source](main.tex) with its bibliography. From this directory, or after extracting the archive, run `tectonic main.tex`, or use `pdflatex -halt-on-error main.tex` twice. The standard `article` class and the `geometry`, `amsmath`, `amssymb`, `amsthm` and `hyperref` packages suffice. The paper requires no generated data, external figures, shell escape or bibliography database.

The archive also includes 16 Python files in `anc/`. After extraction, follow `anc/README.txt` for the exact calculations and the numerical regression tests. The exact example checks use the standard library. The floating-point tests also require NumPy.

The [verification guide](../verification.md) describes the [formal proof](../lean/mathlib/AcceptanceDirect.lean), its kernel replay, the exact endpoint example and a numerical protocol constructor for general input. The manuscript is an unrefereed preprint.
