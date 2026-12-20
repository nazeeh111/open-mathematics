# Affine fibres and nowhere-zero vectors over the five-element field

Nazeeh Abdul-Hadi

The manuscript proves the matrix theorem through dimension 22. Its
dependencies include the order-21 theorem, the one-extra-form theorem
through rank 17 and Lemma B of Wu and Peng. The bibliography gives the
revisions. The only input for pdfLaTeX is `fibres.tex`. Use three passes.

Run these checks here, or in `anc` in the submission archive. They need
Python 3.11 or later, Lean 4.19.0 with Std and a C++17 compiler.

~~~sh
python3 -I -B weights.py
lean -j1 -DwarningAsError=true Profiles.lean
c++ -std=c++17 -O3 -Wall -Wextra -Werror plane.cpp -o plane
./plane
~~~

* The Python program tests 33,103 sorted partitions, giving 19 parameter
  triples. It multiplies the binary forms to check the four ordered
  slope tests and eleven coefficient rows. It also checks the integer
  bounds for the character sum and the four nonzero translations of the
  quadratic character.
* Lean checks the compressed parameter table, numerical tail deductions
  and integer inequalities. It does not formalize the geometry, the
  independent-face theorem, Fourier inversion or the matrix conclusion.
* The C++ check is optional. It enumerates the three-dimensional lifts
  in the conditional counting lemma. Expected numbers of normalized
  lifts are 352 and 176. The largest conditional fractions are 504/2360
  and 503/2361. The character argument in the paper gives the uniform
  bound 11/45 without this search. This is a test of that argument
  under its hypotheses.
