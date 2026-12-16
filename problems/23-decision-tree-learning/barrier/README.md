# Uniform proper learning of decision trees and gap constraint satisfaction

The [subsequent direct reduction](../direct/) removes the Label Cover assumption. This page preserves the hypotheses, parameters and verification record of the earlier proof.

[Paper](uniform-learning.pdf) · [Single-file LaTeX](uniform-learning.tex) · [arXiv source bundle](uniform-learning.tar.gz) · [Verification](verification.md) · [Literature check](literature.md)

**Conditional lower bound, 12 December 2026.** A positive answer to [Blanc–Lange–Qiao–Tan Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html) would imply a randomized algorithm for fixed-alphabet binary constraint satisfaction. For some sufficiently small constant $\delta>0$ it would distinguish value one from value at most $\delta$ in time

$$
2^{O(N/\log N)}\operatorname{poly}(|I|),
$$

where $N$ is the number of variables and $|I|$ the input length. The soundness can be fixed before choosing the alphabet. This implication requires no conjecture.

To rule out a polynomial learner, the paper uses **both** of the following assumptions.

1. [Li, Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at rate $3/4$ excludes randomized SAT decision in time $2^{L/(\log L)^{3/4}}$ with error at most one third. Here $L$ counts literal occurrences.
2. The [small-soundness linear-size Label Cover conjecture](https://arxiv.org/pdf/2403.02212v2#page=12) gives perfect completeness, arbitrarily small fixed soundness, fixed alphabets, and a linear number of vertices.

With the second assumption, the displayed running time for constraints transfers to SAT and contradicts the first. Ordinary ETH is unavailable. The [source check](literature.md) explains the distinction. The result leaves unconditional hardness and constant-error learning open.

## Why the model is preserved

* A single Boolean function answers every membership query. Its evaluation uses the public constraint instance, sampled once, and works on all inputs. No satisfying assignment or learned tree is needed to answer a query.
* The error distribution is uniform on independent raw bits. In the balanced version the reduction adds a fresh XOR bit and unused bits. The allowed input size is $s=n$ leaves and the error is $1/n$.
* In a satisfiable instance, one covering row per group exists. Reading each of those rows selects a list of candidates. Comparing two lists in a cluster lets us drop one. Every successful event in the losing list must also occur in the winner. Sparse accepting patterns allow the survivors to be checked with an exact tree, including on rare inputs.
* On a good low-value sample, every shallow partial assignment to the raw oracle has a positive completion on a controlled fraction of its cell. An accurate explicit tree must expose a shallow all-zero cell, which is verifiable independently of any learner. The contradiction accommodates any polynomial bound on the number of output leaves.

## Further results

* The paper separates output size from time in a quantitative lower bound and gives a testing consequence. It covers some accuracies with $1/\varepsilon=n^{o(1)}$. Applying the [earlier guard reduction](../average-depth.tex) gives the barrier even for a comparator with $s=n$ and mean depth at most $2+n^{-a}$ at a specified error $n^{-a-o(1)}$ for any fixed positive integer $a$.
* Theorem 5.5 permits a more expressive output. A node may use any Boolean function of a fixed number of parities, each on arbitrary subsets of the input. The learner may instead return a partition into labeled affine subspaces. For each fixed output-size exponent the hard instances can have a realizing ordinary tree of depth at most a constant times $\log n$. That constant can depend on the exponent.
* The same theorem lets the learner see an exact description. One version gives the entire Walsh expansion and real multilinear polynomial. Another gives a DNF with at most $(\log n)^{1+\gamma}$ terms of width at most $(\log n)^\gamma$. A third gives the entire binary-field polynomial of degree at most $(\log n)^\gamma$. Here $0<\gamma<1/4$ is arbitrary and fixed. Each version uses at most $(\log n)^{1+\gamma}$ relevant variables.
* For a target of fixed positive-label probability $m/2^t$ strictly between zero and one with $m$ odd, a polynomial-time learner works at uniform mean depth at most $2+2^{1-t}$. It can respect the original comparator's leaf budget. Under the two conjectures every larger constant mean bound is hard at some accuracies. For balanced targets the threshold is **three**.
* Section 7 strengthens the [earlier XOR embedding](../xor-deadlines.tex). Unrestricted learning reduces to balanced targets with $s=n$, error $1/n$ and all but $o(n)$ variables relevant. At every width $b$ their distance from XORs on disjoint blocks of at most $b$ variables is $(1-b/n)/2+o(1)$, uniformly in $b$. A pruning argument shows the limiting bound is sharp.
* Appendix A checks the [ICML proceedings](https://proceedings.mlr.press/v306/soltani-moakhar26a.html) against their stated hypotheses. The counterexample tests the influence normalization, both score lemmas, both phase durations and the exact and relaxed split rules. The sampled result bounds the probability of achieving the split cap and the error target together under specified pooling conventions. None of these greedy claims is used to prove general computational hardness.

The [main Lean theorem](lean/Barrier/Uniform.lean) checks the two-call implication for all sufficiently large constraint systems, including the choice of parameters. It proves that suitable public encodings exist and that every encoding satisfying those rules works.

## Reproduction

The [finite replay](code/replay.py) uses the standard library in Python 3.10 or newer. Run from this directory.

~~~sh
python3 -B code/replay.py
python3 -B -m unittest discover -s code -p 'test_*.py' -v
python3 -B code/scale_witness.py
python3 -B code/test_threshold.py
~~~

The [Lean project](lean/) pins Lean 4.19.0 and mathlib. From its directory, with Lake and the matching toolchain available, run

~~~sh
lake exe cache get
lake build Barrier
lake env lean -DwarningAsError=true Acceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean
lake env lean -DwarningAsError=true --run Smoke.lean
~~~

The first command downloads cached dependencies. The next three build the proof, check the promises and conclusions separately, and replay the project declarations through the kernel. The final command exercises the verified evaluator and the [zero-certificate search](lean/Barrier/Extract.lean) on a nine-bit example, followed by the two orientations of a comparison of overlapping lists. The source archive contains only the standalone manuscript. Extract it in a new directory and run pdfLaTeX on the source three times.

To rebuild the archive and PDF together, run `python3 -B package_preprint.py` here with pdfLaTeX on the path. The [packager](package_preprint.py) checks that two clean builds from the archive agree byte for byte. The checked edition used TeX Live 2026. Pass `--keep PATH` to retain the two build directories and logs at a new location.

[The reduction](code/reduction.py) includes the public oracle, a constructor given a cover for small examples, and an interface to a hypothetical unrestricted learner. The [formula code](code/formulas.py) constructs the DNF and binary polynomial. The [spectral code](code/spectrum.py) builds the real polynomial, its Walsh expansion and the two stages of comparisons. The [affine checks](code/affine.py) implement the guard refinement and back substitution. The [address construction](code/address_frontier.py) includes a four-call decoder. The [learner](code/threshold.py) implements the small-excess case of Proposition 6.2. The [verification record](verification.md) specifies which results were checked in Lean, which were enumerated and which are paper proofs.

## Contributions

Nazeeh Abdul-Hadi chose the learning question, specified the exact uniform-query model and weak properness, and directed the comparison with proposed reductions and the recheck of the published bounds. Codex developed the new reduction, proofs, programs, formalization and manuscript. Separate AI reviewers checked the argument in fresh contexts. Their reviews are internal verification, not external peer review.
