# Learning monotone decision trees with arbitrarily nested graph gates

[Paper](nested.pdf) · [LaTeX](nested.tex) · [arXiv source bundle](nested.tar.gz) · [Start without an arity bound](code/discovery.py) · [Graph algorithm](code/learner.py) · [Lean statements](../barrier/lean/EdgeGateAcceptance.lean) · [Verification and contributions](verification.md)

**Theorem 1.2 removes the height condition for width two.** The earlier [width-gate paper](../weighted-gates/) recovers an expression even when two equally tall children of a gate appear in one term. Its time bound for writing the tree can then grow at every level. Here the learner writes the tree in polynomial time for the width-two class regardless of how many times such a choice occurs.

This is a constructive partial answer to [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The general monotone case remains open.

## Inputs and guarantee

The learner is given a dimension $n$, a leaf bound $s$, an accuracy $0<\epsilon<1$ and a callback for an increasing Boolean function on $n$ bits. Some ordinary tree of at most $s$ leaves must compute the target. Only the answer bit to each membership query is available.

The structural promise is a hidden expression formed by the following operations.

* A graph gate on any number of inputs accepts if two selected vertices share an edge. A singleton can also suffice. This is a monotone 2-DNF. The dual operation gives a monotone 2-CNF.
* Any increasing gate on at most $d$ inputs is allowed.
* Any position can be replaced by a function of a disjoint block of fresh variables.
* The rule can test a dominant input. Transferring a one from any other position to that input never decreases the value. The two branches can use overlapping sets of remaining variables.

The deterministic total time is $2^{O(d)}\operatorname{poly}(n,s,1/\epsilon)$, including the cost of writing every occurrence of every subtree. This is polynomial for $d=O(\log(2ns/\epsilon))$. The output is a single ordinary decision tree of uniform error at most $\epsilon$. It may be larger than $s$ and may lose monotonicity. Neither the graph, the substitutions, the initial order of tests nor $d$ need be supplied.

The [arity search](code/discovery.py) starts at two and increases the trial value after a reported insufficiency. There is always a trial with $d=n$ for $n>2$ if necessary. Requiring large arity can give exponential runtime. To use only a named trial, call `learner.learn(n, s, eps, oracle, d=2)`. This can raise `blocks.Unsupported` when the trial is insufficient.

## Run an example

Use Python 3.10 or later in [code](code/). A five-cycle has two literal vertices and three vertices controlled by disjoint pairs of bits. A pair selects its vertex when both bits are one.

```python
from fractions import Fraction
from discovery import learn
from core import predict, shape

def query(x):
    # The bottom two bits are the literal vertices of a five-cycle.
    y = x & 3
    for j in range(3):
        if (x >> (2+2*j)) & 3 == 3:
            y |= 1 << (j+2)
    return bool(y & ((y >> 1) | ((y & 1) << 4)))

tree, info = learn(8, 256, Fraction(1, 32), query)
print(shape(tree), info["arities"], info["membership"])
print(sum(predict(tree, x) != query(x) for x in range(256)))
```

This run asks 194 distinct membership queries and writes a 32-leaf tree of depth eight. The last line checks all 256 assignments and prints zero. The tree is a Boolean at a leaf and a tuple of a one-bit mask and two children at a test. The verifier can use the target again. The tree itself has no oracle access.

For a larger example, put two recursive copies at adjacent vertices of a four-clique with one private neighbor per vertex. In [the two-level run](code/examples.json) the learner uses 4,526 queries and returns an exact 443-leaf tree on 22 variables. The dual also gives 443 leaves. The family in Section 8.1 has unbounded minimum height in the previous guarantee, even for logarithmic $d$. The [cutoff test](code/cutoff.json) counts actual errors of two inexact trees on 27 bits.

## How the algorithm pays for the tree

At each graph gate split off the children computing disjunctions. Every one answer among these can force some other vertices to be tested. For a given set of forced positions, keep the maximal selections of disjunctions that give exactly that set without already winning. These are the profiles.

The [weighted graph algorithm](code/learner.py) reserves distinct neighbors to pay for moving some tests earlier and solves a smaller game on the remaining vertices. It can use more tests than an optimal strategy. [A five-vertex calculation](code/matching.json) shows why the comparison includes one spare unit per tested vertex.

In Theorem 4.4 the proof follows two kinds of paths in an arbitrary hidden tree. Random branch choices bound the fourth moment over the profiles. Deterministic choices bound the most expensive profile. Together they keep the coefficient of $\log s$ fixed throughout the induction. Neither path simulation occurs in the learner.

The limits matter. Terms of length three can activate a pair without forcing a vertex. Section 8.2 gives increasing functions with small trees whose expressions in this class would require arity $n$. The example rules out automatic recovery of the representation from the leaf bound. It poses no general lower bound against learners.

## Reproduce

With the repository layout intact, from this directory run

```sh
set -eu
out=$(mktemp -d)
for name in arities census cutoff examples exception matching optima
do
    python3 -BO "code/$name.py" > "$out/$name.json"
    cmp "code/$name.json" "$out/$name.json"
done
python3 -B package_preprint.py
```

The tests use the standard library and the preceding [recovery](../weighted-gates/code/recover.py) and [composition](../hierarchies/code/) modules. The packaging script builds twice from the single-file source archive and checks byte equality. It requires pdfLaTeX, amsart, amssymb, microtype and hyperref. No submission occurs.
