# Projections and nowhere-zero vectors over the five-element field

Nazeeh Abdul-Hadi

Run pdfLaTeX on `projections.tex` three times. All references and details
of the finite tests are in the manuscript. No auxiliary program generates
input for the TeX build.

From this directory (`anc` in the submission archive, `projections` in
the repository), use Python 3.11 or later and Lean 4.19.0.

```sh
python3 -I -B check.py
python3 -I -B cap.py
lean -j1 -DwarningAsError=true Profiles.lean
```

* `check.py` verifies the arithmetic table against 50,561 sorted weight
  partitions. It also checks all 1,600 normalized planar list assignments
  and 4,368 five-element subsets of the projective torus in the plane.
* `cap.py` searches for nine affine columns compatible with the six
  columns at infinity. The counts of recursive calls starting at size
  two are 90, 3190, 27981, 2144, 0, 0, 0, 0. The search imposes just
  the two necessary conditions in the paper. It does not exclude general
  quinary linear codes of length fifteen, dimension five and distance nine.
* `Profiles.lean` computes the surviving triples of Table 1 by kernel
  reduction. It imports only Std and prints an axiom report for each row.
  It does not formalize the projection lemma, the geometric reductions,
  the affine search or the resulting matrix theorem.
