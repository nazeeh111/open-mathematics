# The cost of maximum-degree splits in decision trees

[Paper](peak.pdf) · [LaTeX](peak.tex) · [arXiv source](peak.tar.gz) · [Checks, credit and scope](verification.md) · [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50569534318/job/156037982074)

Suppose a Boolean target has an ordinary tree of depth at most $D$ on $n\ge D$ bits. At each node of a prediction tree, choose any field and look at the multilinear polynomial of the **current target restriction**. Test a variable from any monomial of maximum degree. Recompute after each answer.

**Theorem 1.1.** The worst-case log leaf count is $\Theta(\min\{n,D^2\})$. The upper bound gives exact computation using one field. For any fixed $0\le\lambda<1$ the lower bound holds even for balanced targets, with up to $\lfloor\lambda D\rfloor$ exceptions on every path and uniform advantage as small as $2^{-\xi D}$ for some $\xi>0$ depending on $\lambda$. Advantage means one half minus the prediction error.

## What changes if the term may be shorter?

Write $d$ for the current degree. A term of size $a$ can be used if $(1+h)a+g\ge d$, for $0\le h\le1$ and integer $0\le g\le D$. The choice of field can still change at every test.

* Allowing an additive loss of $g$ changes the sharp logarithmic cost to $\min\{n,D^2/(g+1)\}$ up to constants.
* For positive relative slack and a fixed positive exception fraction less than one, at advantage $2^{-u}$ the order is
  $$\min\left\{n,\frac{D}{h}\ln\left(1+\frac{hD}{g+1+hu}\right)\right\}$$
  uniformly for integers $1\le u\le\xi D$.
* With no exceptions, the same lower bound holds. The exact upper bound sets $u=0$ in the formula. The orders agree for $u\le D^\alpha$ for each fixed $\alpha<1$. See Theorem 1.2 for the full statement.

At $s=2^D$ and $n=D^2$, the strict rule can force $s^{\Omega(\log s)}$ output leaves. This conclusion applies even to a learner allowed arbitrary adaptive membership queries. It is a restriction on the output. If the builder first changes a small fraction of the target labels, the obstruction can disappear. [Wang's prior conditional answer](../prior/) treats unrestricted explicit trees.

## Reproduce

Run these commands from this directory with Python 3.10 or later, assertions enabled, and pdfLaTeX installed.

```sh
set -euo pipefail
for name in phases markers claims activation wagers; do
    python3 -B "code/$name.py" | cmp - "code/$name.json"
done
python3 -B package_preprint.py
```

[The simulation](code/phases.py) accepts a known binary tree with leaves 0 or 1 and internal nodes given by triples of bit index, zero child and one child. It imports the tree operations from the [earlier compiler](../degree-splits/code/compiler.py). For example, from the `code` directory, try the following.

```python
from fractions import Fraction
from phases import simulate, query
t = (2, (0, 0, 1), (1, 1, 0))
out, skipped = simulate(t, h=Fraction(1, 3), g=0)
assert all(query(t, x) == query(out, x) for x in range(8))
```

The [Lean consumer](../barrier/lean/PeakAcceptance.lean) states the test condition directly on the truth table and the error bound as a sum of signed agreements. The [verification record](verification.md) identifies which steps of the lower bound remain in the mathematical proof.
