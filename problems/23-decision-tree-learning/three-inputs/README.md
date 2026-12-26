# Signed subcube expansions and proper decision tree learning

[Paper](intervals.pdf) · [LaTeX](intervals.tex) · [arXiv source bundle](intervals.tar.gz) · [Boolean combinations](code/alternate.py) · [Hidden gates](code/learner.py) · [Lean 4](../barrier/lean/SliceAcceptance.lean) · [Verification, sources and credit](verification.md)

**Which large blocks must a decision tree inspect together?** A gate can choose among many of them. If each fixing of the other inputs leaves at most three relevant candidates, we can handle the choice with no new height charge on the candidates. The identity of the three can depend on the fixing. The [previous guarantee](../weighted-gates/) permitted one.

This gives a constructive partial answer to [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). We also give a separate learner for Boolean combinations of a fixed number of increasing DNFs of fixed width. Both learners are deterministic. They ask for individual bits of the target truth table and return a single ordinary decision tree with error at most $\epsilon$ on independent fair bits. The time includes writing all copies of all subtrees. The output may have more than $s$ leaves and need not be increasing. **The general increasing case is open here.**

## Guarantees

* [Theorem 1.1](intervals.pdf#page=2) lets a linear combination of subcube indicators separate a collection of short intervals from an upward closed family with short positive certificates. Even with cancellation, one can cover the required points by negative certificates of bounded total cost. The estimate works for any field and counts a product of prices over each subcube's fixed coordinates.
* [Theorem 1.2](intervals.pdf#page=2) assumes a Boolean combination of $q$ increasing $k$-DNFs. Their inputs can overlap. The time is polynomial in $n,1+M,1/\epsilon$ for fixed $q,k$, where $M$ is the size of any exact linear combination as above. Taking $M=s$ works whenever some ordinary tree of at most $s$ leaves computes the target. The learner receives only $n,\epsilon,b=qk$ and membership access. It recovers the levels of the maximum number of label changes on increasing chains. Only maximal points of the next-to-last level need to be counted in each stage.
* [Theorem 1.4](intervals.pdf#page=3) assumes an increasing target with an $s$-leaf upper bound and a hidden expression as in Definition 1.3. The time is polynomial in $n,s,1/\epsilon$ for fixed width $k$, fixed charged height $h$ and small-gate arity $d=O(\log(2ns/\epsilon))$. The learner receives $n,s,\epsilon,d,k$ and membership access.

In the last theorem an expression can substitute on disjoint blocks or branch on a dominant position with overlapping cofactors. Every intermediate function must be increasing. Gates are arbitrary up to arity $d$, and can also be increasing $k$-DNFs or $k$-CNFs of any arity. A width gate may mark any number of positions subject to the three-candidate condition above, evaluated before substitution. A path pays one only on entering an unmarked position of a width gate. Its maximum payment defines $h$. Neither the expression nor its marks nor $h$ are given.

As an example, accept when at least four centers are on or some center and its own private input are both on. Mark all the private inputs. When four centers are on the answer is fixed. Otherwise only the private inputs of the selected centers can matter. Section 8 iterates this choice and proves a separation from two earlier sufficient conditions. This separation concerns representations. It gives no lower bound for other learning algorithms.

## Run from this directory

Use Python 3.10 or newer with the project tree intact. The code reuses the earlier [gate recovery and accounting](../weighted-gates/code/) and their project dependencies. There are no third-party Python requirements. Each oracle takes an integer in $[0,2^n)$, with bit zero least significant. The resulting tree is either a Boolean leaf or a triple of a one-bit mask, the zero subtree and the one subtree.

```sh
python3 -BO example.py
```

[This example](example.py) replaces each of four private inputs by a majority on three fresh bits. It runs the learner twice, checks every prediction of the full tree, and emits that tree and the results of stopping at every depth. The optional shortening step outputs zero on unfinished paths as soon as their total mass fits half the requested error.

| Test limit | Leaves | Mistakes out of 65,536 | Inputs stopped early |
| ---: | ---: | ---: | ---: |
| 9 | 200 | 4,608 | 8,192 |
| 10 | 264 | 1,792 | 3,584 |
| 13 | 416 | 0 | 0 |

At tolerance $1/8$ the first certified limit is ten. The exact error there is $7/256$. The limit comes from counting unfinished paths and does not use the labels of the test inputs.

For the first learner the following example uses two increasing 2-DNFs with overlapping inputs and takes their exclusive OR.

```sh
cd code
python3 -BO - <<'PY'
from fractions import Fraction
from alternate import learn_combination
from core import predict, require, shape

def target(x):
    a = bool(x & 7 and x & 56 or x & 448 and x & 3584)
    b = bool(x & 9 and x & 576 or x & 36 and x & 2304)
    return a != b

t, info = learn_combination(12, Fraction(1, 8), target, 4)
wrong = sum(predict(t, x) != target(x) for x in range(4096))
require((info["queries"], shape(t)["leaves"], wrong) == (3181, 84, 239))
print(info, shape(t), wrong)
PY
```

## Reproduce the eight reports and the preprint

From this directory, run the following with a POSIX shell. The full replay includes the exact optimum comparisons. The final command requires pdfLaTeX with `amsart`, `amssymb`, `microtype` and `hyperref`.

```sh
set -eu
(
  cd code
  tmp=$(mktemp)
  trap 'rm -f "$tmp"' EXIT
  for f in interpolation profiles levels census families_test fractions_test optimal short
  do
    python3 -BO "$f.py" > "$tmp"
    cmp "$tmp" "$f.json"
  done
)
python3 -B package_preprint.py
```

[Verification](verification.md) describes the separate Lean checks, exact scope, literature comparisons, review and remaining obstruction.
