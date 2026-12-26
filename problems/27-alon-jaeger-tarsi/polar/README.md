# Polar forms and one extra linear form

The rank-21 result says that for any invertible matrix over F₅ of order at most 21 and any additional nonzero linear form, there is a nowhere-zero input whose output and extra evaluation are both nowhere zero. Equivalently, the ordinary witnesses span the whole space. The other two results concern lists of 25 labels in rank 11 and 34 labels in rank 16 subject to the proper-subspace bound in Theorem 1.1.

## Reproduce the finite checks

Run from this directory or the source archive's `anc` directory with Python 3.10 or later, a C++17 compiler named `c++`, and no third-party Python modules.

```sh
python3 -IB examples.py
python3 -IB replay.py
```

The replay builds in a temporary directory. It recomputes the searches without solver files, compares the integer tables and checks that each new pass takes the preceding deferred count as its input count. The final deferred counts must all be zero. The C++ program passes the deferred cases themselves to the next search. The longest computation is the plane search. An interruption leaves the search incomplete. The executables can also be run separately. For example, `c++ -std=c++17 -O3 plane.cpp -o /tmp/ajt-plane && /tmp/ajt-plane` requires only `plane.cpp` and `shapes.h`.

| Source | Quantity to check |
| --- | --- |
| `four.cpp` | Five rows by length, horizon weight and doubled point. Every completed zero product has derivative rank at least six. The rows include the number of horizon types, prefix count, completed zero count and the counts at ranks six through ten. |
| `shapes.h`, `plane.cpp` | 611 representatives at length 13, 79,224 at length 14 and 26,760 at length 15 with nontrivial compatible cubics. At length 15 the two codimensions are checked separately. |
| `groups.cpp` | 119, 2,261 and 9,434 records in the three quadrangle cases. No triple is compatible. The index 31 denotes no extra point. For an extra point sum the rows indexed 0 through 30. |
| `three.cpp` | The four rows of the rank-21 three-check test. Of 57,072 configurations, 56,992 pass the coefficient test and the remaining 80 have five triples on a line. |

`examples.py` checks the forced weight-three relation in the paper's length-14 example. It checks all 480 invertible matrices of order two with all 24 extra nonzero forms, rejects an invertible ternary counterexample to lowering the field threshold, and verifies witness bases on eight reproducible matrices at each of orders 11, 15, 16 and 21. These are direct tests of the interpretation of the result. The proof over all inputs is in the manuscript.

## Lean 4

Use Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` with its dependencies on the Lean search path. Run in a disposable copy. Only `Numbers.lean` can be checked with the standard distribution alone.

```sh
set -eu
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for name in Numbers Branch Witness
do
  lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
```

The three files print axiom dependencies. `Numbers.lean` covers numerical implications, including the rank bounds, the shared-mark inequality, and the correction lists on a plane. `pencilBound` and `fourLists` use kernel evaluation and have no axiom dependencies. `Branch.lean` proves the rank and intersection inequalities for the radical search in arbitrary finite dimension. `Witness.lean` proves that avoiding every additional nonzero form, one at a time, is equivalent to spanning by witnesses for the given matrix. These proofs use no unproved problem-specific assumptions. The geometric implications, the cohomology argument and the exhaustive programs are outside Lean, as are the combined F₅ theorems.
