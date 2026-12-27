# Learning monotone decision trees with unequal input costs

[Paper](search.pdf) · [LaTeX](search.tex) · [Source bundle](search.tar.gz) · [Learner](code/learner.py) · [Example](example.py) · [Lean statements](../barrier/lean/BudgetAcceptance.lean) · [Verification and credit](verification.md)

**A partial result for [Section 4 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4).** Given membership access to an increasing Boolean target with an ordinary tree of at most $s$ leaves, this deterministic learner writes one ordinary decision tree of uniform error at most $\epsilon$. Its training time is polynomial when the number of affordable subsets defined below is polynomial. The numbers of distinct membership queries and output leaf occurrences are polynomial for every promised target. **The general polynomial time bound remains open.**

## What a path can afford

A gate may have many inputs. Some can be exchanged without changing the gate, even though they take different amounts of work to evaluate. Other inputs may have entirely distinct roles. The learner keeps track of how many of these groups a path can visit.

Assume any hidden formula of increasing gates on disjoint children. Its raw variables are distinct, all slots are relevant and trivial gates have been suppressed. No formula, partition, rank or other structural information is supplied. Height and arity are unrestricted.

* Put $b=\lceil\log_2 s\rceil$ and $h=3(7b+1)$. Decision tree rank counts the fewest possible worst-case mistakes when predicting the successive answers on a fixed tree. Take the minimum rank $R_h(g)$ over fresh trees allowed to leave an answer unresolved only after at least $h$ probes.
* A module is a set of positions on which all nonconstant sections agree when the exterior is fixed. For each child take the maximum $\lambda$ of $R_h$ on its modules, including the child itself. Its price is zero if $\lambda=1$, and $\lambda$ otherwise.
* At each gate form the classes under transpositions of its slots preserving the gate. Price each class at the minimum child price in that class. Count the subsets of classes with total price at most $7\max(0,b-1)$. Let $A$ be the largest of these counts, or one for a single bit or constant.

[Theorem 1.2](search.pdf#page=3) gives total time $\operatorname{poly}(n,s,1/\epsilon,A)$, including all copies of the subtrees. In particular, it suffices that at every gate with $m$ classes, all but $O(\log(2ns))$ classes have price at least $\delta\log_2 m$ for a fixed $\delta>0$. A shortest certificate gives a lower bound on the horizon rank after taking the minimum with $h$.

[Section 7](search.pdf#page=19) gives an example with exponentially many addresses in the number of controls. Some addresses ask different questions of the same large group of bits. Most ask about different functions on disjoint blocks. Counting either all subsets of classes or all affordable subsets of individual slots gives a superpolynomial bound on this example. Combining prices with classes gives a polynomial bound. [Proposition 7.2](search.pdf#page=21) also compares the [companion learner](../gate-rank/subsets.pdf) using sibling leaf pairs and a cover of interacting inputs. Each guarantee can succeed when the other is too large.

## Run the learner

Use Python 3.10 or later with this project tree intact. The code uses the standard library and the project's [tree](../gate-rank/code/trees.py), [list](../gate-rank/code/sandwich.py) and [minimization](../gate-rank/code/incidence.py) utilities. In this directory run the following command.

```sh
python3 -BO example.py
```

The [example](example.py) writes the two learned trees as JSON and checks them after reading that representation back. An internal node is `[index, zero, one]`, with coordinate zero the least significant bit. Leaves are zero or one. The target has three control bits and three disjoint five-bit majorities. With one control on, it returns the selected majority. With no controls on it returns zero, and with two or more it returns one.

| Run at tolerance $1/4$ | Training queries | Leaves | Depth | Unfinished mass | Errors on 262,144 words |
| --- | ---: | ---: | ---: | ---: | ---: |
| Default | 2,211 | 64 | 8 | 0 | 0 |
| Shortened | 2,211 | 46 | 7 | $9/64$ | 18,432 |

The optional shortening pass uses the mass of unfinished paths. Checking every word is a separate audit after training.

For a callback of your own, the training interface takes the raw dimension, a valid upper bound on leaves, the tolerance and a function accepting an integer mask of ones. This small example runs from `code/`.

```sh
cd code
python3 -BO - <<'PY'
from fractions import Fraction
from learner import learn
from trees import demand, predict

def target(x):
    return int(x.bit_count() >= 2)

tree, info = learn(3, 6, Fraction(1, 5), target)
demand(all(predict(tree, x) == target(x) for x in range(8)), "wrong prediction")
print(info)
PY
```

The Python result is either a bit or a `trees.Node` whose `bit` is a single-bit mask. Its two subtrees are `low` and `high`. The exported example converts masks to indices. The tree can be evaluated without the oracle. Internal tables are used during training only.

## Reproduce the results

From the directory containing this README, run the following with a POSIX shell. The last command also needs pdfLaTeX with `amsart`, `amssymb`, `microtype` and `hyperref`.

```sh
set -eu
(
  cd code
  tmp=$(mktemp)
  trap 'rm -f "$tmp"' EXIT
  for f in clocks projection census traces hidden family histories
  do
    python3 -BO "$f.py" > "$tmp"
    cmp "$tmp" "$f.json"
  done
)
python3 -B package_preprint.py
```

[Verification](verification.md) records the proof boundary, sources, independent checks, data and remaining obstruction.
