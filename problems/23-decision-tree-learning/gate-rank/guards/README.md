# Learning monotone decision trees with shared tests

[**Read the paper**](../guards.pdf) · [**Try the six switches**](https://nazeeh111.github.io/research/decision-tree-learning/guards/) · [Run the learner](../code/README.md#nested-bounded-occurrence-gates) · [Lean 4](../lean/README.md#nested-bounded-occurrence-gates) · [LaTeX](../guards.tex) · [Source bundle](../guards.tar.gz)

**A question that costs 100 can beat a question that costs one.** The reason is what you can skip once you have the answer.

[![Six switches connected by the pairs ab, bc, cd, ay, cy and yz. Starting at a costs 1 plus at most 208 more, for 209. Starting at c costs 100 plus at most 108 more, for 208.](switches.png)](https://nazeeh111.github.io/research/decision-tree-learning/guards/)

## Why start at c?

Imagine a lamp that turns on when both ends of any line are on. You want a guarantee even on the most expensive path.

* **If c is on**, a single yes from b, d or y lights the lamp. If all three are off, no edge can work. Checking all three costs $1+2+105=108$.
* **If c is off**, only ab, ay and yz remain. Ask about a. If it is off, check yz. If it is on, check whether b or y is on. The larger bill including a is $1+105+2=108$.

In both cases the initial 100 brings the worst total to **208**. Starting at a or b costs at least **209** even with an optimal continuation. The [calculation on pages 8–9](../guards.pdf#page=8) works for a whole range of prices. The interactive example lets you change the price, pick a starting question and follow either answer at every step.

## What happens when a switch hides another decision tree?

Suppose the lamp has three ways to turn on. A capital letter stands for another test that might itself be expensive.

| The lamp turns on when all of these are on | A switch used only here |
| --- | --- |
| b and X | b |
| z, X and Y | z |
| c and Y | c |

X appears twice. So does Y. If X is off, one answer rules out the first two rows. Only the third row is still possible. The difficulty is to discover that structure when the only supplied information is the lamp's answer to each setting you choose.

The [learner](../code/alternatives.py) finds groups of rows that depend on the same marked inputs. A group can have several ways to be enabled. It first checks which groups can still matter. It reuses a shared answer on a path. The final output is an ordinary tree, so a question reached from two branches still needs two copies.

### A run you can reproduce

Give X and Y five switches each. Each looks for two neighboring ones along its own line. Together with b, z and c, that makes thirteen bits. The learner receives a size bound of 156 leaves and a deliberately loose error allowance of 15/32. It receives no formula or grouping.

| What we checked | Result |
| --- | ---: |
| Answers requested from the target | 565 |
| Actual leaves in the returned tree | 14 |
| Longest path | 4 questions |
| Errors across all 8,192 settings | 2,455 |

The run [records all 14 paths](../code/evidence/alternative_choices.jsonl). The learner selected the overlapping groups itself. The two strategies in the last comparison scored 14 and 22 under the paper’s cost bound. Those scores measure the cost of the programs. The first score happens to match the number of leaves here.

From the repository root, with Python 3.10 or later and no third-party packages, run

```sh
cd problems/23-decision-tree-learning/gate-rank/code
python3 -B replay.py --only alternative_choices guard_choices guard_scores
```

Each report should print a line beginning with `Verified`. [The Python example](../code/README.md#nested-bounded-occurrence-gates) shows how to supply your own membership function. For a second example with a tighter accuracy target, a [15-bit layered function](../code/evidence/guard_paths.jsonl) gave a 10-leaf tree with exactly 1,024 mistakes on 32,768 inputs, or 1/32.

## What is proved?

The [COLT 2022 question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) asks for a polynomial-time learner. A monotone function can never switch from one to zero when a bit increases. An ordinary tree tests one input bit at each internal node. Uniform error gives every input setting the same weight.

**[Theorem 1.2](../guards.pdf#page=3) is a constructive partial result.** The deterministic learner takes only the dimension, a leaf bound, an error tolerance and the ability to query the target. It recovers the lists of minimal explanations for both answers and writes a single tree. Its polynomial time bound includes finding the groups, rejected attempts, rare branches and every copied subtree.

The guarantee requires a hidden formula on disjoint inputs. At a gate, write the minimal ways to force one, or use the ways to force zero. Each input position belongs to at most a fixed number of rows. Mark some positions and group rows with the same marks. Each group using marks needs one private mark. A path may take only a bounded number of steps into unmarked inputs. Repeated marked inputs can continue to any depth. Gates with logarithmically many classes of interchangeable positions may also appear without a depth bound.

**[Theorem 10.1](../guards.pdf#page=28) shows why a natural shortcut can fail.** A greedy rule counts pairs of opposite explanations that agree on which bit can change the answer. Even after it recomputes the explanations for both candidate replies, the rule can need more leaves than any polynomial allows at error 1/128. The bound covers the orders and scoring rules specified in the paper. It does not cover every possible choice of question.

**The general case remains open.** In the three rows ab, bc, cd, the middle row has no switch of its own. Checking b first leaves either cd or the question of whether a or c is on. The comparison tree can always skip one of the four bits. [The final page](../guards.pdf#page=38) explains why this breaks a key step in the proof.

## Where to check the details

| Question | Evidence |
| --- | --- |
| Why can we charge these tests together? | [The coefficient argument](../guards.pdf#page=10) · [Formal proof of the full path](../lean/Monotone/GatePath.lean) |
| How does the learner find the groups? | [Column search](../guards.pdf#page=22) · [Lean proof](../lean/Monotone/MarkSearch.lean) |
| How do we count all the copies? | [Expansion and error](../guards.pdf#page=24) · [Code](../code/guards.py) |
| Can the greedy comparison be checked independently? | [92-bit example](../guards.pdf#page=29) · [Exact arithmetic](../code/verify_scoring.py) |
| Which claims have formal proofs? | [Coverage and dependencies](../lean/README.md#nested-bounded-occurrence-gates) · [Evidence and contributions](../verification.md) |

The demonstration also works offline. Open [board.html](board.html) in a local checkout with [guards.js](guards.js) and [guards.css](guards.css) beside it. The [diagram source](switches.tex) is separate from the self-contained paper. With Node.js and Python installed, you can cross-check all 76,416 board predictions from this guide’s directory.

```sh
node check.cjs
```

**Preprint** · Nazeeh Abdul-Hadi, *Learning monotone decision trees with nested bounded-occurrence gates* (2026). The [verification record](../verification.md) describes AI assistance and independent checks. The paper is not peer reviewed.

[More results on monotone targets](../) · [Decision tree learning](../../) · [Open Mathematics](../../../../)
