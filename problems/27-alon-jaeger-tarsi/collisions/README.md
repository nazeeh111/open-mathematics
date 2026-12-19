# Collisions in projections and nowhere-zero vectors in dimension twenty-one

Nazeeh Abdul-Hadi

The only manuscript input is `collisions.tex`. Run pdfLaTeX three times.
The following checks are optional for typesetting. Run them from this
directory (`anc` in the submission archive).

```sh
python3 -I -B weights.py
lean -j1 -DwarningAsError=true Profiles.lean
for test in partition shortening planes
do
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$test.cpp" -o "$test"
    "./$test"
done
```

Use Python 3.11 or later, Lean 4.19.0 with Std, and GCC or Clang for
the bit operations. All field calculations use integers. The C++
programs throw an exception if they find an excluded configuration.
The counts distinguish a completed test from an interrupted run.

* `weights.py` checks 23,374 partitions against the inequalities of
  the earlier projection paper. The surviving triples have q = 2 or 4.
  `Profiles.lean` checks the compressed arithmetic and two numerical
  bounds on the end of the sorted list. Its first theorem has no axioms.
  The second uses only propext, Classical.choice and Quot.sound.
* `partition.cpp` tests 1,608,309 completions of a projective frame.
  In each case some partition into three parts has no coloop in any part.
* `shortening.cpp` independently checks the older quinary code bound in
  Bouyukliev's thesis. The searches start with 111 and 90 differences.
* `planes.cpp` checks the selection of three differences in ranks four
  and five. It reports the seven rows of the table in the paper, with
  call counts beginning at size one. The first three numbers are the
  dimension, the number of coordinate marks and the support size of the
  additional mark (zero when it is absent).

The finite searches and geometric deductions are outside the Lean file.
The bibliography in the paper identifies the earlier mathematical inputs.
