# Checking the hidden control algorithms

[Overview](README.md) · [Theorems](controls.pdf#page=3) · [Programs](code/) · [Formal statements](../barrier/lean/ControlsAcceptance.lean)

## Reproduce the worked examples

Run from this directory in a checkout of the project. Use Python 3.10 or later with the standard library and ordinary assertions enabled. The code reuses [tree operations](../partial-trees/code/by_rank.py) and [fixed sampling](../partial-trees/code/sampling.py).

```bash
set -e -o pipefail
cd code
for tool in demonstrations audit thin_test
do
    python3 -B "$tool.py" | cmp - "$tool.json"
done
```

Each command regenerates its transcript without reading the expected result. A successful comparison is silent.

| Program | What it checks |
| --- | --- |
| [demonstrations.py](code/demonstrations.py) | [Recorded trees](code/demonstrations.json) on the cube, hidden tests sharing bits, reversed coordinate signs, fixed queries, retries and interrupted calls |
| [audit.py](code/audit.py) | [Independent counts](code/audit.json) for restrictions, pairs of words, repairs, influences, sorted scores and the query design |
| [thin_test.py](code/thin_test.py) | [Both signs of thinning](code/thin_test.json), conditional survival probabilities and three trees checked on every input |

**How to use the code.** Represent a word by an integer with position one in the low bit. A tree is a Boolean leaf or a tuple `(mask, zero_child, one_child)` whose mask has a single set bit. Each learner returns the tree and a record of the work. With the current directory set to `code`, this is the example from page 24.

```python
from fractions import Fraction
from random import Random
from learner import predict
from thinning import learn

def oracle(x):
    return bool(x & 64) or (x | 64) == 4095

tree, report = learn(12, 13, Fraction(1, 8), 1, Fraction(1, 2),
                     oracle, coins=Random(24))
print(report["queries"], report["leaves"])  # 2269 13
assert all(predict(tree, x) == oracle(x) for x in range(4096))
```

This call supplies dimension, leaf bound, target error, certificate length, frequency lower bound and an oracle. The final line evaluates the result separately from training. The pseudorandom seed makes the run reproducible. The probability theorem assumes fresh random bits.

[learner.py](code/learner.py) supplies two further interfaces.

* `examples(n, k, epsilon, sample, width=w)` takes an independent uniform `(word, label)` on each call to `sample()`. Its default is to try smaller training sets first and check proposed trees on fresh examples. The extra risk of accepting a bad pilot is at most $1/16$ over all such trials. Together with the final algorithm this still gives success above $2/3$. Use `rounds=0` to run just the $3/4$ theorem. Its sample bound can be enormous.
* `queries(n, k, epsilon, leaves, oracle, width=w)` is deterministic for **individual** control bits. The multiset of words is fixed before the first answer. Repeated words use cached labels. The full cube can be cheaper in small dimensions.

Both interfaces allow `mean=M` in place of the width promise. Use `hybrid=True` with the mean promise for the alternative rate in [Section 7.2](controls.pdf#page=16). Supply positive rational tolerances, for example with `Fraction`.

## What the finite checks establish

1. On the cube 1,101 inputs give yes. All twelve flip counts equal 686 out of 4,096. Using the entire cube as an exact table at error parameter $1/256$ gave an exact 290-leaf tree. A second run gave 341 leaves with 26 accepted trials. It deliberately raised the threshold for large tests to exercise retries, outside the proved setting. Neither measurement of tree size is a universal bound.
2. The ten-bit example on [page 24](controls.pdf#page=24) permits a previously used switch to affect the data rule after the controls are settled. The check visits all $3^{10}=59{,}049$ faces. On 36 faces the controls are settled and a shortest certificate has length two. Two seeded runs, including one with reversed signs on four inputs, each learned a 32-leaf tree with 8,192 training and 640 validation examples. Both trees were correct on all 1,024 inputs.
3. The separate audit makes 1,120 array comparisons, checks 176 couplings and 4,894 joint events, and tests 7,426 score prefixes. A transform of the actual 16-bit query multiset over a field of order 64 checks 65,535 nonempty parities and finds maximum absolute bias $15/64$.
4. For the membership learner, the conditional identities pass 7,418 comparisons for each answer and 7,736 in which the thinning probability is unchanged. On the twelve-bit example the tree uses both single-bit and group selection. Both six-bit examples have seven leaves.

## What Lean proves

[Section 2](controls.pdf#page=5) studies a rare yes answer. Start with $m$ independent uniform rows of bits. A repair can look at all the rows before making them all yes. A column counts if **at least two rows** change there from zero to one. The [packing proof](../barrier/lean/Direct/ControlsPacking.lean) extracts $t$ disjoint short certificates for no when the fraction of yes words is positive and less than $2^{-wt}$. [Rows](../barrier/lean/Direct/ControlsRows.lean) counts forced changes. [Clearing a block](../barrier/lean/Direct/ControlsClear.lean) and [the final count](../barrier/lean/Direct/ControlsTail.lean) bound the fraction of initial arrays admitting **any** repair with at most $b$ counted columns by $2^b(3/4)^t$ when $m\ge 2(w+1)2^w$.

This is an integer counting theorem over arbitrary finite index sets. The entropy and positive association arguments, the mean-depth improvement, the learning and thinning algorithms, their running times and agreement of the programs with the mathematics are proved or discussed on paper and have no end-to-end formalization.

The [integrated run](https://github.com/nazeeh111/open-mathematics/actions/runs/52349610240/job/161913596480) passed all 17 steps on the [verification snapshot](https://github.com/nazeeh111/open-mathematics/tree/5aca9ccc91f31236f01ce0083b9177a7c725e61e/problems/23-decision-tree-learning). Its [workflow](https://github.com/nazeeh111/open-mathematics/blob/5aca9ccc91f31236f01ce0083b9177a7c725e61e/.github/workflows/verify-23.yml) regenerates the data, compiles the proof modules and checks separately stated conclusions. [Kernel replay](../barrier/lean/Replay.lean) includes 19 named results in `Direct.Controls`. The only allowed transitive logical dependencies are propositional extensionality, classical choice and quotient soundness. There are no placeholders or problem-specific axioms in these proofs. The [negative tests](../barrier/lean/reject_changes.py) rejected all 349 altered checks in the project, including six for this result.

For a local check, start in this directory with Lean 4.19.0 and the project's pinned mathlib available.

```sh
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true ControlsAcceptance.lean
```

The last command checks the four conclusions in [ControlsAcceptance](../barrier/lean/ControlsAcceptance.lean) and prints their axiom dependencies. The full workflow separately checks the imported declarations and the altered versions.

## Rebuild the paper

Run `python3 -B package_preprint.py` in this directory with pdfLaTeX, amsart, amssymb, TikZ, hyperref and microtype. The [builder](package_preprint.py) takes a single source file with embedded vector figures and references. It unpacks the archive into two separate directories, runs pdfLaTeX three times in each with shell escape disabled, rejects warnings and box overflows and checks for identical PDFs. The inspected TeX Live 2026 build has 25 pages, 94 internal links, 22 embedded font resources and 13 references. Every page was rendered and inspected visually. Different TeX distributions can produce different PDF bytes.

| File | SHA-256 |
| --- | --- |
| [controls.tex](controls.tex) | `3aeb1f4d99fac6905fdb143f56084f991690005869cdae86e367ba9cbfcfb67d` |
| [controls.tar.gz](controls.tar.gz) | `66fc08fb759f72dc4ab953a7dcc4bc1d1b017d7e37b0076c83630666d3a755d9` |
| [controls.pdf](controls.pdf) | `37a383fed823982133e86a0701fea2f181e422cda3c3a973261f0c9db9001eab` |

## Scope, review and credit

The model was checked against [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). Compare [their almost polynomial learner](https://arxiv.org/abs/2109.00637), [rank and partial labels](../partial-trees/verification.md) and [the existing literature record](../gate-rank/literature.md). The bound here uses additional structure. The general conditional result for arbitrary targets does not supply a monotone learner. Searches of papers, public discussions and repositories through 28 December 2026 found no verified general solution for increasing targets. These checks cannot establish priority.

Nazeeh Abdul-Hadi selected the question, directed the shift to constructive monotone learning and specified the verification and presentation goals. Codex developed the arguments, programs, Lean proofs and manuscript. Independent AI reviews examined the influence estimate, the complete search and the membership learner. They contributed the grouping improvement in Proposition 5.1 and clarified the treatment of parameter encodings, interrupted trials and the scope of the examples. There has been no human peer review or submission by this workflow.
