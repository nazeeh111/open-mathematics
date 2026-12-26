# Learning monotone decision trees with hidden DNF and CNF gates

[Paper](branching.pdf) · [LaTeX](branching.tex) · [arXiv source bundle](branching.tar.gz) · [Learner](code/marked.py) · [Lean statements](../barrier/lean/TollAcceptance.lean) · [Verification and contributions](verification.md)

This is a constructive partial answer to [Section 4 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The target is increasing and some ordinary decision tree with at most $s$ leaves represents it. We know the dimension $n$ and the leaf bound. We may query the function at any chosen input. The learner returns one ordinary tree of uniform error at most $\epsilon$. Its size may exceed $s$ and it can lose monotonicity after truncation.

## Theorem 1.3

The hidden expression can contain the following operations.

* Use an arbitrary increasing gate on at most $d$ positions.
* Use a monotone $k$-DNF or $k$-CNF on any number of positions. Each conjunction of the DNF or disjunction of the CNF contains at most $k$ variables.
* Substitute a function of fresh inputs at any position.
* Test a dominant variable. Moving a one from another variable to it cannot lower the value. The two branches may reuse the same remaining variables in different ways.

The [recovery algorithm](code/recover.py) finds an exact expression and both lists of minimal certificates in time $2^{O(d)}\operatorname{poly}_k(n,s)$ without a height bound. There is a separate condition for polynomial time when writing the tree.

At each width gate we may mark any set of inputs such that each minimal certificate of either sign contains at most one of them. Equivalently, fixing the other inputs leaves at most one marked input relevant. A path pays one when it passes through a width gate on its way to an unmarked input. The height $h$ is the largest sum on an input path. Neither the expression nor the marks nor $h$ are supplied. The algorithm recovers height $r\le(k-1)h$ whenever such an expression exists.

For fixed $k,h$ and $d=O(\log(2ns/\epsilon))$, the deterministic total time is polynomial in $n,s,1/\epsilon$. The cutoff in the proof is

$$
3\left(9D^r\lceil\log_2 s\rceil + \lceil\log_2(2/\epsilon)\rceil\right),
\qquad D=4k(22+9\lceil\log_2 k\rceil).
$$

The implementation can use a smaller certified cutoff and never needs to read more than the support. It takes $d,k$ as trial parameters. Corollary 8.1 explains how to interleave trials without this advice. A trial outside its recognition promise can raise `blocks.Unsupported`. A large height can make tree construction extremely costly.

## Run a hidden example

Use Python 3.10 or later in [code](code/). The low four bits select clique vertices. Each of the next four selects a private neighbor of the corresponding vertex. The graph has an edge among the selected vertices if at least two clique vertices are selected or a selected vertex has its own neighbor selected.

```python
from fractions import Fraction
from marked import learn
from core import predict, shape

def query(x):
    vertices = x & 15
    neighbors = x >> 4
    return vertices.bit_count() >= 2 or bool(vertices & neighbors)

tree, report = learn(8, 15, Fraction(1, 64), query)
print(shape(tree), report["oracle"]["membership"])
print(sum(predict(tree, x) != query(x) for x in range(256)))
```

The program uses 196 distinct membership queries and returns a 15-leaf tree of depth five. The last line compares it against all 256 answers and prints zero. Each internal node is a tuple with a one-bit mask and two children. A leaf is a Boolean. The checker may use the target after learning. The returned tree never uses the oracle.

In [the two-layer example](code/layered.json) each private input is itself such a graph on a fresh block. The 36-bit target was learned exactly with 37,582 queries and 67 output leaves. All four inserted functions could be deferred at the top gate. Proposition 9.2 extends the construction to arbitrarily many layers with height one. Corollary 9.3 gives a variant with a large gap between the minimum leaf count and the extremal-point bound. Section 9.2 also exhibits gates for which competing marked positions force height to grow.

## Why the tree is small

[Theorem 4.1](branching.pdf#page=13) bounds a sum over the negative certificates by comparing with an arbitrary raw tree. The comparison permits probing one block, switching to another and returning to the first. [Lemma 7.1](branching.pdf#page=18) shows that the costs of functions separately selectable by the other inputs add. A deferred input retains its price until the choice has been made. This pays for the required side tests without charging every possible child for a single computation.

The [ordinary evaluator](code/prices.py) illustrates the simpler rule for few successive width gates. A [single preferred input](code/preferred.py) allows long chains. The [main learner](code/marked.py) permits simultaneous marks and shares its pricing and tree expansion routines with these versions. All use the signed-term and block machinery in [the disjoint substitution learner](../hierarchies/). See the [literature comparison](../direct/literature.md) and [remaining problem](../gate-rank/research.md).

## Reproduce the checks

From this directory with the repository layout intact, run

```sh
set -eu
out=$(mktemp -d)
for suite in exhaustive parse_costs coefficients families capacity all_marks choices layered long_chain
do
    python3 -BO "code/$suite.py" > "$out/$suite.json"
    cmp "code/$suite.json" "$out/$suite.json"
done
python3 -B package_preprint.py
```

For the full 14,287-variable compiler regression, run `python3 -BO code/long_chain.py --full`. It can take several minutes.

The packaging command creates a one-file archive, extracts and builds it twice with pdfLaTeX in clean directories, and checks byte equality. It requires amsart, amssymb, microtype and hyperref. All bibliography entries are in the source. No external submission occurs.
