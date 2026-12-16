# Finite proof certificates

From the parent `lean` directory run `./regenerate.sh` to regenerate the proposed dictionaries, interval families and signed-weight proofs. This step uses Python 3 and C++17. A Lean replay would use the checked-in Lean files directly; a full replay has not yet been independently reproduced.

[generate_residuals.cpp](generate_residuals.cpp) examines the 272 ordered joins of distinct source words, with start phases 0–255 and factor lengths up to 180. It checks internal factors once per source letter, using the next letter cyclically as the right neighbor. It first tests letter parity and then a necessary tiling condition, advancing to the end of the longest substring with a disjoint mate in the factor. A paired tiling has at most ten pieces and forces each advance to reach a new piece endpoint.

[residuals.tsv](residuals.tsv) records 241 positions using five space-separated fields, the left and right source letters, start phase, length and literal word. [residual-word-indices.tsv](residual-word-indices.tsv) indexes the 179 distinct words in order of first appearance. The maximum length is 34.

[boxes.cpp](boxes.cpp) groups interval cases in rectangles. It writes one binary tree for each internal representative and each crossing join. An S or E node routes an interval by its start or end. A B leaf specifies an outer envelope, a common inner interval, and ten proposed advances. The Lean files are written to check the advances against the occurrence masks and the width-12 repetition bound. An R leaf points to a residual occurrence. In total 6,563 rectangles and 241 residual occurrences cover all 151,833 parity-eligible cases.

[residual-weights.tsv](residual-weights.tsv) gives a word index, positive integer scale D and a list of signed integer weights. Every two disjoint occurrences of the same block carry total weight at most D. The whole word weighs more than 5D. Thus five equal-block pairs cannot tile it. The Lean checker tests every matching length, which matters when weights are signed. The external verifier checks the same inequalities using Python integers.

```sh
python3 generate_weight_proof.py --verify-only
```

To repeat weight discovery, run `python3 certificates/find_weights.py` in an environment with NumPy. A simplex calculation proposes rational weights, which are scaled and checked exactly before they are written. All 179 certificates can be checked exactly with the Python standard library (a Lean check is also provided) without solving an optimization problem.
