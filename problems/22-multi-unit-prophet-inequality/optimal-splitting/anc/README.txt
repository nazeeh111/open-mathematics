Shortening i.i.d. prophet policies by sorting cutoffs
Nazeeh Abdul-Hadi

Build the paper
---------------
In the directory containing shorten.tex, run this command three times.

    pdflatex -no-shell-escape -halt-on-error shorten.tex

Use a TeX distribution with amsart, amssymb, booktabs, microtype, TikZ
and hyperref. The single source contains the bibliography, all five
figures and the data tables. No network access, separate graphics,
BibTeX run or execution of ancillary code is needed for the PDF.

Check the calculations
----------------------
From the same directory, using Python 3.10 or later, run

    python3 -I -B anc/verify.py

All inputs are included. Only the standard library is used. The driver
checks the input files, runs each calculation, and compares all four
reports with the expected digests. To inspect a calculation on its own
or try modified parameters, run the corresponding script directly.

    python3 -I -B anc/check.py
    python3 -I -B anc/brackets.py
    python3 -I -B anc/dual.py
    python3 -I -B anc/controls.py

check.py starts from Table 2. It verifies the two contraction tests,
bounds the exact solutions, propagates the two terminal costs up each
tree and checks Tables 1 and 3, including the ordering of slopes.
The word S means take and R means pass. The column called minimum uses
different extremizers for different histories.

brackets.py checks the two infima separately. It bounds all laws from
below using policy coverage. It bounds each infimum from above using
one finite law and all ordered samples. It uses no root enclosures.

dual.py gives wider bounds by integrating in the transformed cutoff
variable and applying linear inequalities. It uses six input intervals
certified by check.py and the value bounds from brackets.py.

controls.py tests signed rounding and requires six deliberately
incorrect changes to fail. They are made in memory only.

Optional formal verification
----------------------------
Support.lean uses Lean 4.19.0 and Mathlib at revision
c44e0c8ee63ca166450922a373c7409c5d26b00b. They are separate
dependencies for this optional check. With those imports available to
the lean command, run

    python3 -I -B anc/verify.py --lean

Alternatively, from an existing Lake project with that version built,
run lake env python3 -I -B /path/to/anc/verify.py --lean. The driver
checks the Lean version and the eight dependency reports. The Mathlib
revision is controlled by the caller's project. The formal results cover
the local rearrangement and propagation inequalities, and the algebra
of the example with conditional means. The numerical results and the
global policy comparison rely on the paper's proofs.

Reproducibility
---------------
The repository also contains recorded outputs and the script for
constructing the source archive. Neither is required for these tests.
The labels "beta", "last" and "sorted" refer to the three rows of
Table 1, in order. All bounds used for decisions are rational.
