# Charging data requests in monotone decision tree learning

[Manuscript](simulations.pdf) · [LaTeX](simulations.tex) · [arXiv source bundle](simulations.tar.gz) · [Learner](code/learner.py) · [Tree export](example.py) · [Verification and credit](verification.md)

**Constructive partial result for [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4).** The learner receives the dimension, a leaf bound $s$, an accuracy $\epsilon$ and membership access to an increasing target. It recovers both lists of minimal certificates and writes an ordinary decision tree with uniform error at most $\epsilon$. The output may be larger than $s$. The algorithm is deterministic. The time guarantee uses structural conditions. **Polynomial total time for all monotone targets remains open.**

## What changes for triples

Think of a gate with address inputs and many data inputs. After fixing the address, three data inputs can matter. The three may overlap arbitrarily across addresses. Each might itself be computed by a large tree. For example, in $a\land(b\lor z)$ the expensive input $z$ is visible only at $a=1,b=0$. Giving every other input the same value can miss it completely.

A control costs the minimum number of decision-list modules needed to partition its input block. A module is a set of bits on which every nonconstant restriction obtained by fixing the other bits gives the same function. Let $V$ be the minimum number of tests with two leaf children in an exact tree. The conditions concern the hidden structure. No address, partition, list, price or formula is supplied.

* [Theorem 1.5 and Corollary 1.6](simulations.pdf#page=4) give polynomial time on arbitrarily deep canonical formulas when each prime gate has controls of total cost $O(\log(2ns))$ leaving at most three relevant data inputs, and every child has $V$ at most the square root of the parent's $V$. There is no restriction on how many pairs occur. The proof feeds answers to large inputs in the order they are requested. The general statement uses a fixed residual arity and a condition on the exterior of expensive subsets.
* [Theorem 1.7](simulations.pdf#page=5) gives another option when one child is exceptionally large. In each three-input restriction involving that child, it suffices that at least one partner be a decision list or have the order-two control bound throughout its **entire canonical subtree**. A matching finds light partners. Two simulated paths bound the cost of the remaining partners, and a logical independence check permits a restart.
* [Theorems 1.2 and 1.3](simulations.pdf#page=3) apply the pair rule and a [price alternative](../gate-rank/subsets.pdf) gate by gate. The earlier [section theorem](../gate-rank/sections.pdf) gives the order-two time regime. Three resumed simulations here reduce the root mistake allowance to $36\lceil\log_2 s\rceil$. A plan using that comparison touches data in one possible support. The optimizer can also select a different price-based plan.

The [weighted hitting-set learner](../gate-rank/histories.pdf) allows whole read-once controls and arbitrary mixed sections on earlier levels, with a purity condition for continued nesting. [Section 9](simulations.pdf#page=25) gives nested majority selectors passing the square-root test and escaping every fixed number of those levels at logarithmic control budget. This separates hypotheses. It does not give a lower bound on what the earlier program actually achieves.

## Run it

From this directory, use Python 3.10 or later. The example exports a complete tree and verifies its serialized form on every word.

```sh
python3 -BO example.py > tree.json
```

The 14-bit selector has three hidden majority blocks. The learner makes 1,870 queries and returns 176 leaves of depth at most 12. Each leaf is the integer 0 or 1. An internal node is `[zero_based_position, low_child, high_child]`, with position zero the least significant bit.

For a dense triple example, run the following from the same directory.

```sh
cd code
python3 -BO - <<'PY'
from fractions import Fraction
from dense import hidden
from learner import learn
from trees import predict

label = hidden(4, 3, False)
tree, log = learn(18, 2700, Fraction(1, 8), label, order=3, resets=True)
print(log["queries"], log["leaves"], log["depth"])
print(sum(predict(tree, x) != label(x) for x in range(1 << 18)))
PY
```

This run printed `6881 630 15` and then `0`. The oracle accepts one integer in $[0,2^n)$. Enumeration is a separate check after training. See the [dense examples](code/dense.json) for an order-three run with the basic search, and [restart tests](code/reset_test.json) for the additional option.

| Target guarantee | Keyword arguments to `learn` |
| --- | --- |
| Pairs and the price alternative | Defaults |
| Three data slots with the square-root condition | `order=3` |
| Include verified deletion at order three | `order=3, resets=True` |
| Higher order with a common list of $B$ exterior words and exponent parameter $N$ | `order=r, power=N, words=B` |
| Add the companion one-sign and sparse procedures | Set a positive integer `density` with `order>=3` |

The default partner benchmark is 36. Changing `benchmark` only adjusts the scale. A different benchmark needs an independent bound on the fees actually obtained in the selected searches. The asymptotic exponents are large. The implementation uses the accepted root's computed fee to choose a smaller cutoff when possible.
