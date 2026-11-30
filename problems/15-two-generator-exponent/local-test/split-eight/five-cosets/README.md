# Decisive 512-point C5-coset test

**Result:** the target survives all bad-power laws in this local permutation model. A 2.8 KB exact Z/4 character certificate also survives the additional proposed good-power parity constraints. This is a local result, not a counterexample for the full affine crown.

Let V=Mat2(F4), C5=<22> in SL2(4), and H=N(C5), the dihedral group of order ten. The orbit of C5 in Q/C5 under V⋊H has 512 points, represented as (v,t), where t distinguishes the two complement cosets. The local group has 1356 bad 2-elements. Its free class-two exponent-eight kernel has 131328 scaled Z/4 coordinates.

Left multiplication of the matrix coordinate by C5 and right multiplication by C5 give commuting odd-order symmetries of the local law family. Their joint coinvariant has 5424 signed coordinates. The certificates `averaged-dual.json` and `global-dual.json` give character coefficients beta+2 alpha on those coordinates. Pullback gives a character on all raw coordinates. It kills every local bad relation and has value **two** on the original target. In particular the 25-term averaged target survives as well.

## Independent replay

From this folder:

```sh
clang++ -O3 -std=c++17 check.cpp -o check
PYTHONDONTWRITEBYTECODE=1 python3 verify_dual.py --global
```

Expected output:

```text
checked 735267840 constraints; violations 0
target value 2; full-q replay passes; global extra constraints True
```

The verifier reconstructs the raw character from the JSON and the group model, without an elimination basis or sampled relations. It checks every one of the 1356 bad quotient elements, with no q-orbit reduction. For every kernel index it checks singleton norms at exponents one and two; for every distinct ascending pair it checks the mixed coefficient and central-commutator norm; for every ordered pair it checks the elementary conjugation shear. These are the full coefficients of the norm's quadratic polynomial on integral class-two normal forms, including signed powers. Thus all kernel words and the full normal closure of bad powers are covered.

With `--global`, the verifier additionally checks all 180 invertible translations: all singleton good norms have the same value within their determinant fiber, every two-letter good norm has value zero, and the three nonzero determinant values sum to zero. These extra equalities are the proposed constraints for detecting global parity on this local input orbit; their local consistency does not imply global realizability. Omitting `--global` replays the local-law certificate alone.

## Discovery and resources

`decisive.py --averaged` uses a 12000-row warmup followed by exact separation and exhaustive constraint checks. Two batches of violated constraints sufficed before the dual passed all 29388800 constraints over 56 bad q-orbit representatives. `--global` also includes the extra equalities and uses 68 bad/good representatives. Its final independent replay above expands to all quotient elements and checks 735267840 constraints. Discovery reached 4940 unit and 5416 even pivots; these are ranks of the discovery span, not asserted complete ranks.

One Python process plus one compiled checker suffice. Discovery after the warmup and checker compilation took about two seconds; the warmup took roughly ten seconds in this environment. Peak memory was not measured. Checkpoints and checker fixtures stay in this folder and are ignored by Git.

`search.py` owns the model and exact row generator. Its older 50000-row bounded scan was superseded by this dual certificate. The full 3072-point Q/C5 action remains untested here; ten further complement cosets lie outside this local orbit.
