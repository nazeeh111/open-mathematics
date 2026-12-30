# Reproducing the prime searches

[Overview](README.md) · [Manuscript](moves.pdf) · [GitHub replay](https://github.com/nazeeh111/open-mathematics/actions/runs/52689011891/job/163061010767) · [Verification sources](https://github.com/nazeeh111/open-mathematics/tree/5aa1affb3c07f6e16707b99613cf2084a35aaacd/problems/23-decision-tree-learning/prime-moves/code)

## Run the device

From `code/` with Python 3.10 or later, this reconstructs the nine-bit example in the manuscript. The first two bit positions are V and U, then the three selectors, three line sensors and side sensor Y. The learner receives only the oracle and bounds. An integer at a leaf is the predicted bit. An internal node stores a one-bit mask and two children, low first. The test indices printed below are zero based.

```python
from collections import Counter
from moves import learn
from trees import predict, verify

def device(x):
    if x & 3 == 0:
        return 0
    if x & 3 == 3:
        return 1
    if x & 2:
        return (x >> 8) & 1
    selected = (x >> 2) & 7
    return int(selected == 7 or bool(selected & (x >> 5)))

counts = Counter()
tree = learn(device, 9, 5, 2, b=2, slack=1, counts=counts, direct=False)
assert counts["queries"] == 104
assert verify(tree, 9, device) == (7, 49)
assert all(predict(tree, x) == device(x) for x in range(512))
path = []
assert predict(tree, 77, path) == 1
print([(mask.bit_length() - 1, bit) for mask, bit in path])
```

The optional `W` argument defaults to the per-setting bound `w`. The default `direct=True` permits a shortcut on small cubes. On this device that version uses 97 actual queries and gives the same tree. The parameter `slack` is $L$ in the paper. For the interval guarantee use `b=1, slack=0`. For live height $h$ use `b=max(1,h), slack=max(0,h-1)`. The implementation assumes monotone answers. Failure with proposed bounds does not certify the nonexistence of a representation.

## Replay the finite checks

Run in this article directory with Bash and Python assertions enabled. No Python packages are required.

```bash
set -e -o pipefail
cd code
python3 -B check_all.py | cmp - check_all.txt
python3 -B check_examples.py | cmp - check_examples.json
python3 -B check_labels.py | cmp - check_labels.txt
```

| Source | What is checked |
| --- | --- |
| [primes.py](code/primes.py) | A common cache of minimal positive and maximal negative inputs. Exact reconstruction by interpolation with a cap on the downward closure of the polynomial supports. |
| [moves.py](code/moves.py) | Deterministic walks, integer prices, common-set trials, merged weights and a search for the last controls. |
| [trees.py](code/trees.py) | Depth feasibility, expansion into separate nodes, and independent evaluation of both extreme completions at every leaf. |
| [check_all.py](code/check_all.py) · [output](code/check_all.txt) | All 199 increasing truth tables through four bits with 2,880 placements. The 7,454 compiled trees have 58,131 leaf occurrences and agree on all 115,492 tree-input pairs. Every nonconstant target in the zero-budget check is rejected. |
| [check_examples.py](code/check_examples.py) · [output](code/check_examples.json) | The three membership runs in Table 1, a 3,125-walk explicit comparison, an interior winner, 1,296 three-term price profiles and a 35-bit pruning test. The last test supplies five primes and checks 101 leaf subcubes. It omits oracle recovery. |
| [check_labels.py](code/check_labels.py) · [output](code/check_labels.txt) | A separate computation of connectivity with data pins and of persistence. All 44,398 control restrictions in the small census, 25,708 lifts and the seven-bit strict example of Remark 2.3. |

The algorithm counts paths by integer arithmetic. The example with 152,587,890,625 walks uses sixteen propagation rounds. Numerical votes in [the certificate](code/check_examples.json) retain multiplicities. The ratio of actual target calls to logical requests varies because one new boundary point can answer many later requests.

## What Lean checks

Use the pinned Lean 4.19.0 toolchain and the project mathlib dependency. Starting in this article directory, run

```bash
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true SweepAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -B reject_changes.py
```

[The acceptance file](../barrier/lean/SweepAcceptance.lean) checks eight consequences. [Kernel replay](../barrier/lean/Replay.lean) includes 72 named results in fourteen new modules. Only propositional extensionality, classical choice and quotient soundness occur in the acceptance reports. No placeholder proof or problem-specific axiom is used. [The negative controls](../barrier/lean/reject_changes.py) reject ten changes to the new statements, among 386 project checks. The job linked above completed all 21 steps, including the three Python comparisons.

- [Two prices](../barrier/lean/Direct/SweepCost.lean) · [fixed representatives](../barrier/lean/Direct/SweepGrid.lean) · [endpoints](../barrier/lean/Direct/SweepFace.lean) · [live joins](../barrier/lean/Direct/SweepBridge.lean) · [block counts](../barrier/lean/Direct/SweepBlocks.lean) · [interval paths](../barrier/lean/Direct/SweepPath.lean). The integer grid gives at most two blocks per size. If neither side produces a dense block, the projected endpoints are linked.
- [Exceptional bits](../barrier/lean/Direct/SweepCount.lean) · [lifting through pins](../barrier/lean/Direct/SweepLift.lean) · [small pools](../barrier/lean/Direct/SweepMoves.lean) · [local alternatives](../barrier/lean/Direct/SweepMix.lean). The formal version uses Theorem 1.2. It includes the existence of the required pure half-subset in more than half the lists when the outside set is too large.
- [Changes of control word](../barrier/lean/Direct/SweepMass.lean) · [total gains](../barrier/lean/Direct/SweepWalk.lean) · [coordinate votes](../barrier/lean/Direct/SweepCap.lean). These prove the counts used to normalize the walk transfers. [Weight conservation](../barrier/lean/Direct/SweepBalance.lean) proves a finite summation lemma under explicit arrival and transfer inequalities.

The formal work covers those statements on finite types. It does not assemble a machine-checked learner. The paper proves that the search supplies the required inequalities and accounts for its time, queries, fallback and output. The sharper global-prime version, arbitrary reclassification arguments, and asymptotics are also paper proofs. Lean does not certify the Python implementation.

## Paper and review

Run `python3 -B package_preprint.py` from this directory with pdfLaTeX, amsart, amssymb, booktabs, TikZ, microtype and hyperref. The [builder](package_preprint.py) extracts the single-file archive twice and makes three passes in each clean directory with shell escape disabled. On TeX Live 2026 the outputs matched. All 19 pages, six figures and the examples table were rendered and checked visually. The PDF audit found embedded fonts, 69 internal links and six distinct reference targets. Different installations may change the bytes.

| File | SHA-256 |
| --- | --- |
| [moves.tex](moves.tex) | `6012883d71314a77e8d80977002c744896270df4cfbb8e59c623c9aee6e500ae` |
| [moves.tar.gz](moves.tar.gz) | `c8d36a3e2219e95f79c82a25a7bc981cb6fa20627814491adfcd445c44d26527` |
| [moves.pdf](moves.pdf) | `e932cbee137012de0abaa364e8e0b50fdaa16dbea17cbbf44a759a96ef961c7b` |

The benchmark and scope are [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The [literature comparison](../gate-rank/literature.md) distinguishes earlier activation and marker guarantees from the present local test. The four cited project PDFs and their sources were compared with the indicated Git revisions. The searches cannot certify priority.

Nazeeh Abdul-Hadi selected the problem, directed the turn toward a constructive learner for monotone targets and set the standards for review, verification and presentation. Codex developed the price and walk arguments, combined them in the exact learner, proved the structural comparisons, and produced the Lean files, implementations, checks, figures and text. Independent AI reviews contributed the stronger starting-pair formulation, the precise charge comparison, the nine-bit mixed test and the zero-height correction. These were computational and mathematical reviews. No human peer review or submission has taken place through this workflow.
