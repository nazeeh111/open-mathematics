# Checking the sign and learning results

[Overview](README.md) · [Manuscript](lists.pdf) · [Build script](package_preprint.py) · [GitHub verification job](https://github.com/nazeeh111/open-mathematics/actions/runs/52815941013/job/163489256899) · [Pinned verification sources](https://github.com/nazeeh111/open-mathematics/tree/05167c6cd20bd58b2a926df10708aa51b81d7ec7/problems/23-decision-tree-learning/)

## Eight switches

Run in [code](code/) with Python 3.10 or later. Read the bits in increasing order of position, with $a$ the low bit. Each of the four masks names one pair. The first recursion independently finds the minimum leaf count. On a subcube with different extreme labels, every exact tree must begin with one of the remaining bits. The learner receives only an oracle, two size bounds and the accuracy.

```python
from fractions import Fraction
from functools import cache
from profiles import evaluate, learn

def lamp(x):
    pairs = (3, 12, 48, 192)
    return x.bit_count() >= 3 and any(x & p == p for p in pairs)

@cache
def optimum(high, low):
    if lamp(high) == lamp(255 ^ low):
        return 1
    return min(optimum(high | bit, low) + optimum(high, low | bit)
               for bit in (1 << i for i in range(8)) if not (high | low) & bit)

def size(t):
    return 1 if isinstance(t, int) else size(t[1]) + size(t[2])

assert optimum(0, 0) == 49
stats = {}
tree = learn(lamp, 8, 49, Fraction(1, 8), stats=stats)
assert stats["queries"] == 234 and size(tree) == 66
assert all(evaluate(tree, x) == lamp(x) for x in range(256))
```

The tree may be larger than the optimum. The optimum recursion is a check on this example only. It plays no role in [the learning algorithm](code/API.md). All calls to the oracle count, including repairs to incomplete lists.

## Exact finite checks

Starting in this directory, run in Bash with assertions enabled.

```bash
set -e -o pipefail
cd code
python3 -B check_product.py | cmp - check_product.txt
python3 -B check_profiles.py | cmp - check_profiles.txt
python3 -B check_cores.py | cmp - check_cores.txt
```

| Source and reference output | What to check |
| --- | --- |
| [Signs](code/check_product.py) · [output](code/check_product.txt) | Six lists, 21,276 faces and 37,760 pairs of a face and a maximizing input. The arithmetic is exact. A feasible cover and a matching packing certify the two full-cube costs for each example. |
| [Learner](code/profiles.py) · [checks](code/check_profiles.py) · [output](code/check_profiles.txt) | The 199 increasing truth tables through four bits, 2,880 inputs, 14,213 faces and 3,791 real calls. Also 5,058 small incidence matrices and a larger example with 513 distinct unions. |
| [Compulsory positions](code/check_cores.py) · [output](code/check_cores.txt) | Compare the oracle construction with intersections of complete lists for 1,126 records. Check projections, the eight-switch example and private entries. The last test computes the number of witnesses for six groups of 37 bits by a formula. It does not list those witnesses. |

The 65-bit OR test prescribes legal choices for the local search and checks the rest of the learner, including the switch after 64 marked answers. The 12-bit OR test uses reduced budgets to reach the error cutoff. The 83-bit example places the relevant bit last and uses all 168 allowed queries. The checks include rejection before an excess query.

## Lean 4

Use the project toolchain (Lean 4.19.0 and the pinned mathlib dependency). From this article directory run

```bash
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true PolyAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -B reject_changes.py
```

[PolyAcceptance.lean](../barrier/lean/PolyAcceptance.lean) states five checks independently of the internal proof structure. The last starts with a finite family of ordinary coefficients, bounds each monomial size and permits zero values. It asks for the explicit constant in Theorem 1.1 on a face specified by pinned positions and their values.

| Claim | Lean sources |
| --- | --- |
| The endpoint slope bound and a selector attaining one | [Oscillating polynomials](../barrier/lean/Direct/PolyWave.lean), [comparison](../barrier/lean/Direct/PolyMarkovCompare.lean), [slope](../barrier/lean/Direct/PolyMarkov.lean), [selector](../barrier/lean/Direct/PolyWaveSelector.lean) |
| From a scalar drop to weights on bits | [Lifting selectors](../barrier/lean/Direct/PolyLift.lean), [averaging](../barrier/lean/Direct/PolyLiftAverage.lean), [cover](../barrier/lean/Direct/PolyCover.lean), [gap bound](../barrier/lean/Direct/PolyGap.lean) |
| From a weighted ball to a face, then back to the starting input | [Packing](../barrier/lean/Direct/PolyPile.lean), [extrapolation](../barrier/lean/Direct/PolyPileExtrapolate.lean), [differences](../barrier/lean/Direct/PolyFlipInterpolate.lean), [return](../barrier/lean/Direct/PolyFlipReturn.lean) |
| Joint protection and ties | [Every maximum of a strict list](../barrier/lean/Direct/PolyJoint.lean), [threshold calculation](../barrier/lean/Direct/PolyTrade.lean), [face bound](../barrier/lean/Direct/PolyBound.lean), [positive comparisons with ties](../barrier/lean/Direct/PolyStrict.lean) |
| Passage to changing edges | [Covering row pairs and double counting](../barrier/lean/Direct/PolyEdge.lean) outside the exceptional directions |

The formalization proves the simultaneous bound, including its use for any function of the test answers. A face is itself a Boolean cube in the free bits. The any-maximum statement applies there after the fixed bits are substituted. For the existence statement the independent coefficient check also handles pins explicitly. The formal cover proof uses minimization of squared deficits. Its extrapolation estimate uses a factorial bound. Both give the paper's stated constants.

The pinned job completed 22 steps. [Kernel replay](../barrier/lean/Replay.lean) includes 74 named claims across 25 new modules. The acceptance statements use only the standard axioms of propositional extensionality, classical choice and quotient soundness. No proof placeholder or new problem-specific axiom is used. [Ten mutations of these statements](../barrier/lean/reject_changes.py) were rejected among 396 project controls.

The sharp symmetric limit, lower constructions, union estimates, search, time bound and separations have written proofs. Lean does not certify these arguments or the Python code. The experiments cannot establish asymptotic bounds.

## Paper and contributions

Run `python3 -B package_preprint.py` here with pdfLaTeX, amsart, amssymb, booktabs, TikZ, microtype and hyperref. The [archive](lists.tar.gz) contains only the source with the figures drawn in TikZ. The builder extracts it into two clean directories and runs three passes per build with shell escape disabled. On TeX Live 2026 the two PDFs were identical. All 26 pages, including the nine figures and the results table, were rendered and checked visually. The audit checked 73 internal links, seven distinct external reference targets and 23 embedded fonts. Other installations may change the bytes.

| File | SHA-256 |
| --- | --- |
| [lists.pdf](lists.pdf) | `dde3d56106d9f6470909fbfe2bcfe11a27fe814781e2c6b4b2d863476db04e51` |
| [lists.tex](lists.tex) | `109f96c5f95b1d52b19b787cd30b2bf9a6fe874d3f29808850a21ce02dc590db` |
| [lists.tar.gz](lists.tar.gz) | `59c10d5407b84badd86ab48a1593219e45e71a47213e9b0cb5b191ae1f529c8b` |

[The comparison with prior work](../gate-rank/literature.md) includes the published model, the fixed-list question, the selector method and the limits of the literature search. Each of the three cited project papers and its source matched the cited revision.

Nazeeh Abdul-Hadi selected the research goal, directed the move to a constructive monotone learner, and specified the standards for independent checks, formal proof and presentation. Codex developed the sign bound, the search with changing exceptions, the examples and the written and formal proofs. It produced the code, illustrations and reproducibility checks. Independent AI reviewers checked the sign calculations, search and examples separately. Their findings informed the treatment of ties, the step that lifts a projected union to the old matrix, the padded example and the distinction between frozen lists and a live cache. No human peer review or submission has taken place through this workflow.
