Ten consecutive horizons for one law in the two-choice prophet problem
Nazeeh Abdul-Hadi

Build the paper
---------------
Run pdflatex -no-shell-escape nearby.tex three times at the top level.
Use a standard TeX Live installation with amsart, booktabs, microtype,
TikZ and hyperref. All figures and references are in nearby.tex.
Compiling the paper does not run the code.

Check the arithmetic
--------------------
Use Python 3.10 or later, with no extra modules. At the top level run

    python3 -I -B anc/verify.py

The two reports are compared with recorded SHA-256 digests. To see one
report alone, run anc/tickets.py or anc/curvature.py in the same way.

The ticket check first bounds the separate four-draw infimum. It compares
two online calculations and two prophet calculations through forty draws.
The argument at forty controls all later horizons.

The curvature check replays the earlier adjacent-differences calculation
and checks the refined bounds of Sections 9 and 10. In the source archive,
anc/original/verify.py is the earlier checker, called by curvature.py,
and differences.txt stores the integer trial table. Three cumulative sums
per column in each of the two blocks recover the original text in memory.
The decoded data and original checker must match their pinned digests. In
the repository the same files are read directly from adjacent-differences.
A floating point proposal in the earlier checker chooses tangent points.
Only verified rational inequalities are used to accept them.

Lean 4.19.0 supplement
----------------------
Tickets.lean proves the example in the original model with arbitrary
independent seeds. It uses a separate four-state certificate for the
benchmark. Window.lean proves discrete implications for abstract arrays
and the numerical comparisons given their displayed real bounds.
The continuous analysis, quadrature, and asymptotic hypotheses of the
array theorems are outside Lean.

At the top level check the source inventory with

    python3 -I -B anc/verify.py --sources

The source archive includes 81 imported project modules and three version
and build files under anc/lean. In the repository use the existing project
at ../monotonicity/lean in place of anc/lean. The standard toolchain and
the Mathlib dependencies fixed by the manifest are external. With those
available, from the top level of the extracted archive run

    cd anc/lean
    lake build Prophet58.BandBound Prophet58.Seed
    lake env python3 -I -B ../verify.py --lean

From a repository checkout, starting inside nearby-law, use

    cd ../monotonicity/lean
    lake build Prophet58.BandBound Prophet58.Seed
    lake env python3 -I -B ../../nearby-law/anc/verify.py --lean

The last command checks the 47 dependency reports against their expected
names and standard axiom sets. A prepared Lean environment can also run
python3 -I -B anc/verify.py --lean directly. Imported compiled modules are
trusted in this step. No compiled dependencies are in the archive.
