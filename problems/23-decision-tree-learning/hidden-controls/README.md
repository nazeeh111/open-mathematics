# Learning monotone decision trees with hidden controls

[Paper, 25 pages](controls.pdf) · [LaTeX](controls.tex) · [Source bundle](controls.tar.gz) · [Run the checks](verification.md) · [Interactive cube](https://nazeeh111.github.io/research/decision-tree-learning/#hidden-controls)

**Twelve switches, eight lights.** Put a switch on each edge of a cube. A corner lights up if all three switches touching it are on. The answer is yes if at least two corners light up. Can we learn a tree for the answer without seeing the wiring?

The first clue seems unhelpful. Flipping any one switch changes the answer on exactly 686 of the 4,096 inputs. But turning a switch off rules out two corners at once. The learner can try a switch and one possible answer, then give the simpler side less time. A failed attempt costs work. A successful attempt gives us an entire subtree to keep. [Figure 1](controls.pdf#page=2) shows the circuit and [Figure 3](controls.pdf#page=14) shows a retry.

## What the learner can do

A **face** is what remains after some bits have been fixed. A **certificate** fixes enough free bits to force an answer. Suppose there are at most $k$ hidden control bits. On every face where all the controls have been decided, some certificate has length at most $w$. It can force either answer. The identity of the bits and even the answer they force can change from face to face.

For an increasing target and fixed $w$, [Theorems 1.2 and 1.3](controls.pdf#page=3) give an ordinary tree with error at most $\varepsilon$ under fair independent bits. The main algorithm succeeds with probability at least $3/4$ using uniform examples alone.

| Quantity | Bound |
| --- | --- |
| Depth of the returned tree | $O_w(k+\log(2/\varepsilon))$ |
| Number of examples | $2^{O_w(k)}(2/\varepsilon)^{O_w(1)}\log(2n)$ |
| Total time including failed trials | $2^{O_w(k)}(2n/\varepsilon)^{O_w(1)}$ |

For a target with a tree of at most $s$ leaves, this is polynomial for $k=O(\log(2ns/\varepsilon))$. The accuracy can vary. A learner with membership queries can draw its own uniform words to label. For individual control bits there is also a deterministic learner that fixes all its queries before seeing any labels.

**Controls may share bits.** A control can be an AND or an OR of any number of literals, at cost one. For an integer threshold with positive weights $a_i$ on literals and cutoff $t$, its cost is $\min(t,1+\sum_i a_i-t)$. Costs add. A bit can still matter after its threshold has been decided. The theorem also allows increasing decision lists on separate blocks whose bits the target uses only through the list outputs. Each nonconstant list costs one. The learner needs a cost bound, with no list of the controls or their supports. [Proposition 10.1](controls.pdf#page=21) gives a growing family where overlapping tests work and logarithmically many individual controls cannot leave bounded certificate width.

## A different route using chosen inputs

[Theorem 9.2](controls.pdf#page=19) needs no controls. Suppose that on **each** face at least a fraction $\alpha$ of its words have a consistent certificate of length at most $u$. On a yes input the learner randomly deletes ones and asks whether the remaining ones still force yes. On a no input it tries the dual experiment with zeros. It uses the short certificates found this way to choose one bit or a group.

Write $R=u^2\log(2u)/\alpha$. With a supplied leaf bound $s$, [the algorithm](code/thinning.py) uses total time $(ns)^{O(1)}2^{O(R\log(2/\varepsilon))}$ and returns a tree of depth $O(R\log(2/\varepsilon))$ with the same accuracy and success guarantee. This is polynomial when $R\log(2/\varepsilon)=O(\log(2ns/\varepsilon))$.

For example, answer yes if bit seven is one or all eleven other bits are one. On every nonconstant face, at least half the words have a one-bit certificate. In the [recorded run](code/thin_test.json), the learner made 2,269 distinct membership queries and built a 13-leaf tree. Checking all 4,096 inputs found no errors.

## Where the proof still stops

An $s$-leaf tree has expected depth at most $\log_2 s$ after removing repeated tests. The same holds on every face. This gives short paths for many words, but substituting $u$ of order $\log s$ in the last bound costs too much. We also have no proof of the required low control cost for every increasing target. The general [COLT 2022 Section 4 question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) remains open in the sources checked.

[Run the learners and inspect the proof coverage](verification.md) · [Compare the rank approach](../partial-trees/) · [Why arbitrary partitions can lose information](../average-cost/)
