# Splitting on high-degree monomials in decision trees

[PDF](splits.pdf) · [LaTeX](splits.tex) · [arXiv source archive](splits.tar.gz) · [Verification, scope and credit](verification.md)

An unrestricted tree can use an address first to decide which data to inspect. This paper asks what happens when the output tree has to split on a variable of a high-degree monomial of the current target.

At a node choose **any field**, take the unique multilinear polynomial on the remaining bits and write $d$ for its degree. At factor $H$, any variable in a term of degree at least $d/H$ can be tested. The choice of field may change at each node. Up to $\lfloor\lambda D\rfloor$ other tests are allowed on each path. Here $D$ bounds the ordinary depth.

## Results

* For fixed $0<\lambda<1$, $n\ge D$, integer $H\ge2$ and uniform advantage $2^{-u}$, Theorem 1.1 gives a worst-case log leaf count of order
  $$\min\{n,D(1+\log_H(D/u))\}$$
  uniformly for $1\le u\le\zeta D$ with $\zeta<1$ fixed.
* With no exceptions the same lower bound holds. For any fixed $\alpha<1$ and $1\le u\le D^\alpha$, the sharp order is $\min\{n,D(1+\log_H D)\}$ with or without a positive fraction of exceptions. The upper bound at this scale gives exact prediction.
* In the [finite example](code/check.json) on 26 bits, the exact minima are 100 leaves unrestricted, 290 at the maximum degree and 231 at factor two. Giving the factor-two rule one or two exceptions per path reduces this to 146 or 100. The appendix describes the recurrence. The corresponding [earlier four-bit example](../degree-backdoors.pdf) separates binary-degree splitting from unrestricted splitting but loses the gap when the field can change.
* Proposition 3.4 gives a separate uniform prediction cost at bounded degree by using a function sensitive at every coordinate of one input.

The tree builder can know the whole target. The lower bound holds for the output rule, irrespective of how membership queries are asked. A general learner may choose different splits or work with a nearby target. [Wang’s prior conditional answer](../prior/) applies to the full query model.

## Reproduce

From this directory, use Python 3.10 or later with assertions enabled.

```sh
set -euo pipefail
for name in check groups histories; do
    python3 -B "code/$name.py" | cmp - "code/$name.json"
done
python3 -B package_preprint.py
```

[The compiler](code/compiler.py) takes a known binary tree. Its leaves are 0 or 1 and an internal node is a triple of the bit index, zero child and one child. The second return value counts skipped tests in the simulations. For example, the following checks all 64 possible inputs of the two-bit-address example with groups of size one.

```python
from compiler import compile_tree, example, measure, query
source = example(1)
compiled, skips = compile_tree(source, H=2)
assert all(query(source, x) == query(compiled, x) for x in range(64))
print(measure(compiled), skips)
```

Run the example from the `code` directory. The PDF build uses pdfLaTeX and the standard packages named in the source. It extracts and compiles the one-file archive twice and requires identical outputs.
