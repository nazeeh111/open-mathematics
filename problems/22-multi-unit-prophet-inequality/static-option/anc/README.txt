Adding a static threshold to an i.i.d. prophet policy
Nazeeh Abdul-Hadi

1. Typeset the paper

From the directory containing option.tex, run the following three times.

    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error option.tex

Use a TeX installation with amsart, amssymb, booktabs, microtype, TikZ
and hyperref. The paper contains its references, tables and four vector
figures. No ancillary code, external images or network access are
needed by pdfLaTeX.

2. Check the computations

Use Python 3.10 or later. Python's standard library suffices. In the same
directory run

    python3 -I -B anc/verify.py

This checks input digests, runs the three calculations below, and checks
their complete text outputs. Individual runs are also supported.

    python3 -I -B anc/four.py
    python3 -I -B anc/paths.py
    python3 -I -B anc/envelope.py

four.py takes the nine numbers in each probability column of Table 1
as exact. It also proves inequalities on a box around them and matches
the integer bounds used in Table.lean. It checks the law in (6.1) by
enumerating all 256 ordered samples, and handles the continuum of
static thresholds by polynomial subdivision.

paths.py enumerates the actual records for the rational policy with
the 1 percent switch to the top fifth. It checks the affine cut and
its shared residual using the Bellman comparators of the four-value law.

envelope.py encloses the probabilities of the exact rule and verifies
the box used by four.py. It checks the two optima, both fixed mixtures,
the active sets and signs used in the necessity proof. The file
split.py is the calculation from Shortening i.i.d. prophet policies
by sorting cutoffs, included unchanged as an input. The archived copy
comes from the optimal-splitting directory at commit
ba85e65311389e83168bbb16fc3d1c425d6d5aa5 of
https://github.com/nazeeh111/open-mathematics

3. Optional Lean proofs

The submission includes the project source dependencies under anc/lean.
The compiler and external library sources are separate prerequisites.
Use Lean 4.19.0 and the Mathlib version in the Lake configuration,
revision c44e0c8ee63ca166450922a373c7409c5d26b00b.
First check the local project sources with

    python3 -I -B anc/verify.py --sources

With the pinned dependencies available, build the three imports in
the extracted project and run the two proofs.

    cd anc/lean
    lake build Prophet58.Calibrated Prophet58.LayerPay Prophet58.Seed
    lake env python3 -I -B ../verify.py --lean

If using an existing environment with these modules and versions built,
run python3 -I -B anc/verify.py --lean from the paper directory in that
environment. The driver checks the 70 project modules and three version
and build files, runs Lean on both files, and verifies all 17 theorem
dependency reports. The source inventory does not itself authenticate
compiled objects. Use a clean project build for that purpose.

Backup.lean checks the improvement from a positive additive payment,
including the infimum over product laws and independent random seeds.
Table.lean checks the twenty-term integer bounds on the entire unit
interval for the top-fifth mixture and at one layer for the top-17-percent
mixture. The Python programs link the integer tables to the tree.
See Section 6.4 for the formal scope. The minimax and limited-support
theorems have mathematical proofs in the paper.
