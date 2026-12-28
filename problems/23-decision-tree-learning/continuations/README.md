# Learning monotone decision trees by retaining two comparison paths

[Paper](paths.pdf) · [LaTeX](paths.tex) · [arXiv source](paths.tar.gz) · [Membership learner](code/learn.py) · [26-bit tree](code/tree.json) · [Checks and credit](verification.md)

**One part of a rule can be arbitrarily expensive to evaluate.** This can happen at every level of a hidden formula. The [theorem](paths.pdf#page=3) gives two precise conditions below. A polynomial-time learner for every increasing target is still open.

The learner can ask a yes-or-no question about any input it chooses. It knows how many bits there are, a bound $s$ on the number of leaves in some exact tree, and the desired error $\epsilon$. It never sees that tree. The output is another decision tree, which may have more leaves. It gives a wrong answer on at most an $\epsilon$ fraction of the inputs, with each input equally likely. The algorithm is deterministic. This is a partial answer to [Section 4 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4).

## Why two paths help

Suppose that one setting of a few switches selects the rule **A AND (C OR G)**. Each letter can stand for a whole group of bits. Evaluating G might be very expensive.

| A | C | Result |
| --- | --- | --- |
| 0 | Either | 0 |
| 1 | 1 | 1 |
| 1 | 0 | G |

If we try A and C both off or both on, we miss G every time. If we evaluate A and C first, we risk discovering later that the switches selected a different rule. We may need two other expensive groups and have already spent much of our budget.

The proof follows two paths through a tree known to exist. On one path it supplies low values for a set of groups, and on the other it supplies high values. It pauses each path as soon as it has tested the required shared groups. Even if the next switch rules out G, the cost already spent on each path bounds how much more that path can spend. This gives a bound on the cost of finding the other groups. The learner itself searches a list of possible sets of tests. It never needs the two hidden paths as input.

## When the running time is polynomial

An increasing rule is one where changing a bit from 0 to 1 can never change the output from 1 to 0. The learner discovers how the target breaks into smaller increasing rules on disjoint groups of bits. At each rule that cannot be broken down further, called a *prime gate*, two conditions suffice. Pure AND and OR gates are handled separately.

1. **Few controls.** After setting the controls, at most three other groups can matter. Which three matter can change with the setting. Each control group can be split into blocks evaluated by decision lists. The total number of such blocks must be $O(\log(2ns))$ at that gate.
2. **Comparable sizes among the largest groups.** Measure a rule by the fewest tests with two leaf children in any exact tree for that rule. Call this count $v$ for the gate. For some fixed $\gamma>0$, group counts above $v^{1-\gamma}$ must be within a fixed factor of one another. If only one group is above the threshold, it automatically qualifies. There is no separate condition on the cost of the other two groups in its triple.

For instance, with $v=65{,}536$ and $\gamma=1/4$, only group counts above 4,096 are compared. If the fixed factor is two, counts of 7,000 and 9,000 pass. Counts of 5,000 and 20,000 fail this test. Failing the test means this theorem gives no time guarantee.

[Section 9](paths.pdf#page=22) compares this condition with [the earlier partner rule](../two-data/simulations.pdf#page=5) and [weighted levels](../gate-rank/histories.pdf). The example separates the stated conditions. A different argument in the earlier paper can handle that example too, as [Remark 9.2](paths.pdf#page=23) explains.

## Run the learner

Run this from the directory containing this README with Python 3.10 or later. No external packages are needed. The target accepts when at least two of the first three bits are on, or when all thirteen remaining bits are on.

```sh
cd code
python3 -BO - <<'PY'
from fractions import Fraction
from learn import learn
from trees import predict

def label(x):
    return int((x & 7).bit_count() >= 2 or x >> 3 == 8191)

tree, log = learn(16, 45, Fraction(1, 2), label)
print(log["queries"], log["leaves"], log["depth"])
print(sum(label(x) != predict(tree, x) for x in range(1 << 16)))
PY
```

The oracle takes an integer in $[0,2^n)$, with position zero the low bit. Training in this example uses 549 membership queries. The returned tree has 34 leaves and depth 12. The last line separately checks all 65,536 words and finds four errors. [Three unresolved leaves](code/cutoff_check.json) cover a total mass of $3/4096$.

The defaults `denominator=4` and `spread=1` give the example threshold and factor above. In general, $\gamma=1/\mathtt{denominator}$ and the factor is $2^{\mathtt{spread}}$. The depth bound in the proof is conservative. The code uses the tighter bound it obtains for the particular tree. It tries the search for triples and the earlier search by price. See [verification](verification.md) for its exact scope.

## A tree that uses the new choices

From `code/` run the following.

```sh
python3 -BO example.py
out=$(mktemp -d)
python3 -BO example.py tree > "$out/tree.json"
cmp "$out/tree.json" tree.json
python3 -BO inspect_tree.py
```

The [26-bit selector](code/example.py) has four address bits and four blocks of 8, 4, 6 and 4 raw bits. Its [report](code/example.json) records 14,885 membership queries, 5,092 leaves and depth 22. The [serialized tree](code/tree.json) uses integer leaves and internal nodes of the form `[position, low, high]`. The [independent checker](code/inspect_tree.py) verifies every leaf at its decisive extreme. This certifies all 67,108,864 labels.

At 315 leaves the tree queried a combination of groups that no single switch setting needs together. Those paths cover 1,835,008 inputs. A separate [exact comparison](code/comparison.json) gives local cost 10 when each path must stay inside the groups used by one setting and 9 when the path can use the additional sets, using the same control choices and request fees. These numbers concern the cost of the local plans. No optimal raw leaf count is asserted.
