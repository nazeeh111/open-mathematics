# Exterior contraction and one extra form

The paper gives homogeneous avoidance over F₅ through rank 20 for lists of maximum surplus one. It also excludes two blocking lists at higher surplus under bounds on every proper subspace. The first uses 23 labels in rank 10 and the second uses 32 in rank 15.

## Exact checks

Run these commands here or in the archive’s `anc` directory. Use Python 3.10 or newer and a C++17 compiler. The search does not use an optimizer or a saved table of selected configurations.

```sh
python3 -I -B fourteen.py
python3 -I -B profiles.py
python3 -I -B instances.py
c++ -O3 -Wall -Wextra -pedantic -std=c++17 planes.cpp -o /tmp/ajt-critical-planes
/tmp/ajt-critical-planes
```

- `fourteen.py` normalizes the three heaviest directions and checks the top coefficients of the twelve-factor products over the 31 projective points. It checks both mixed and distinct-double coefficients in the 96 exceptional configurations.
- `profiles.py` lists the proper projections meeting the numerical bounds at the three ranks, including the cases removed later by geometry. It also tests the sumset on five distinct directions for all sixteen step choices.
- `instances.py` gives reproducible matrix examples with extra forms. It certifies a partition into two bases for each sublist of length twice the rank and checks the vectors on the original coordinates and rows. These are tests, separate from the general proof.
- `planes.cpp` tests the necessary equations of the rank-four lemma. It normalizes a cochain on a five-point configuration and uses exact elimination modulo five. The branch order is deterministic. Memoization is local to a fixed frame. The final two counts are leaf visits and visits with at least six pairs. The program checks the required incidence inequality at each such visit. The rows count visits under the chosen frame convention, so a configuration can occur more than once.

```text
length rank frames orbits retained nodes systems leaves pairs
15 4 248000 717 51 15663 35994 0 0
16 3 3120 20 6 2066 579 5 5
16 4 248000 717 51 157873 176227 9 9
```

The earlier theorems and their finite computations are cited in the paper and are separate inputs to the proof. The repository verification record links their sources.

## Lean 4

`Arithmetic.lean` uses Lean 4.19.0 with Std. `Blocks.lean` also needs mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` as pinned by the repository's formal project. With that environment on the Lean search path, run the following commands.

```sh
lean -j1 -DwarningAsError=true Arithmetic.lean
lean -j1 -DwarningAsError=true Blocks.lean
```

The first file checks rank inequalities, two multiplicity lists and the exact five-list sumset. The second proves general incidence bounds for two families of finite sets. In the paper the first family consists of the outside parts of lines meeting a fixed line, and the second of the lines skew to it. The count `ordered p` is twice the number of pairs in the same projected direction. The two colours of each skew class can be selected to minimize the product of their weights.

Each file prints its theorem dependencies. No proof uses a placeholder, native decision or a problem-specific axiom. The translation from the geometric configuration, the cohomology arguments, the rank-four search and the final existence theorem at five remain outside Lean.
