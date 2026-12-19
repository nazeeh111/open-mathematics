# Displaced supports in binary Golay pairs

[Paper](mismatch.pdf) · [LaTeX](mismatch.tex) · [Self-contained arXiv source](mismatch-arxiv.zip) · [Source check](../status-2026-12-19.md)

The paper uses the two successive splittings of ordinary sign rows. Translate each resulting ternary support to start at zero. Either may be reflected. Write $D_h$ for the number of positions in the symmetric difference after translating the second support by $h$.

* If $D_h=3$ with $h$ nonzero, the original length is **10**. This bound is sharp.
* If $D_h$ is zero or two for any $h$, including zero, the original length can be halved.
* At a least length $2m$ outside the classical family this gives $D_h\ge4$ when $m$ is even. For odd $m$ it gives $D_h\ge5$ for nonzero shifts and $D_0\ge3$.

The proof has no search bound. Two different initial positions put the ends of the union in different rows. Their Boolean sum then determines both supports by one polynomial division. If the sum has three terms the rows can be read from a periodic word. Its initial runs determine whether the four translated or reflected sets can partition the required interval. The argument leaves open three differences with equal starting positions and the unrestricted length problem.

## Checks

From this directory use Python 3.10 or later with assertions enabled. No external packages are needed.

```sh
python3 -B check.py
python3 -B audit/linear.py
python3 -B audit/binomials.py
```

* [The first script](check.py) directly tests 196,610 Boolean support assignments through degree 14. It compares the periodic formula to the polynomial inverse for 4,096 trinomials through degree 128 up to reflection, including dilations. Of these, 3,028 give a Boolean pair. Checking the four-term disjoint covering leaves exactly the cases below. The script also checks the even dilation argument, reconstructs the signed example at ten and tests the original lag sums.
* [The second script](audit/linear.py) solves the Boolean lag equations by elimination. It checks all 4,095 possible sums with both endpoints present through degree 12 and all 4,560 oriented trinomials through degree 96. It also enumerates ordered sign pairs at every even length from four to sixteen. Among the 1,536 pairs at sixteen, the split occupies the last site instead of the first in 768 cases. The normalization includes the required reflection.
* [The binomial tests](audit/binomials.py) enumerate both ways that two differences can occur. These give 381 solutions in 16,383 trials with unequal initial positions and 1,926 solutions in 1,097,724 trials with equal initial positions. Two signed pairs at length twenty check the compression step for block sizes one and ten.

The placement parameters use $1+z^i+z^d$ with $2i<d$ and unordered end gaps. In every case the half-length is five.

| $d$ | $i$ | Smaller gap | Larger gap |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 3 | 4 |
| 4 | 1 | 3 | 4 |
| 9 | 3 | 1 | 2 |
| 12 | 3 | 1 | 2 |

These calculations test the analytic proof. The proof handles arbitrarily large degrees and lengths.

## Lean 4

[Gap.lean](Gap.lean) includes the selector divisibility obstruction for even dilations, the size test for three residue classes, bounds on initial runs and the two final missing-site arguments. It also checks the underlying ring and index calculations. It treats the properties of the periodic word and the relations among the parameters explicitly as hypotheses of the corresponding lemmas. The splitting, derivation of those properties and the complete theorem are outside this file.

With Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies on `LEAN_PATH`, run

```sh
lean -j1 -s 65536 -DwarningAsError=true Gap.lean
```

The file prints the axiom sets of sixteen results. These are contained in `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or problem-specific axioms.

## Paper and credit

Extract the source archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error mismatch.tex` three times. The references are in the source.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the argument, wrote the proofs and code and prepared the paper. A fresh Codex review checked the case analysis and supplied the direct linear and binomial checks. The final proof incorporates the common reflection at the outer endpoint and uses the selector obstruction for all even dilations. This was an internal review.
