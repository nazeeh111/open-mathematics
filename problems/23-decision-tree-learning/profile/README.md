# Sharp simultaneous approximation of small trees by disjoint XORs

[Paper](disjoint-xor.pdf) · [LaTeX](disjoint-xor.tex) · [arXiv source](disjoint-xor.tar.gz) · [Exact checks](code/) · [Lean statement](../barrier/lean/ProfileAcceptance.lean)

For a Boolean function on $n$ independent fair bits, let $D_b(f)$ be the least error of an XOR of functions on disjoint sets of at most $b$ bits each. One target has to resist approximation at every width. Let $\delta_n$ be the relative distance from $n$ to the nearest power of two. Among targets computable by trees of at most $n$ leaves we prove

$$
e_n=\min_f \max_{1\le b\le n}\left|D_b(f)-\frac{1-b/n}{2}\right|
=\Theta(n^{-1/3}+\delta_n).
$$

The result is unconditional. The same order holds for balanced targets, for approximants with at most two factors, or both. For example, one eight-leaf selector depends on six bits. At width two the best single function of two bits makes 24 errors on 64 inputs. Two disjoint factors reduce this to 16. Further factors cannot improve it.

## Why two factors matter

A tree that reuses many variables is already computable on fewer than $n$ bits. Otherwise a cut at about two thirds of the logarithmic depth leaves many subtrees whose bits are private to them. A split of the prefix coordinates lets two disjoint factors each recognize a different group of paths. Randomly selecting paths limits interference. Centering a private sign makes a wrong guess contribute zero correlation on average. An extra random sign cancels the cases where both factors predict or neither does.

In the other direction, an address selects a tree with private routing bits and private final signs. With $d$ addresses the two error terms have orders $d/n$ and $1/\sqrt d$. Choosing $d$ near $n^{2/3}$ gives the matching exponent at powers of two.

## Between powers of two

Put $x=n/2^{\lfloor\log_2 n\rfloor}$. All four minima have a common limiting curve $G$ with $e_n=G(x)+O(n^{-1/3})$. Its maximum is $(3-2\sqrt2)/2$, attained at $\sqrt2$. The following formulas give the proved values and bounds.

| Normalized dimension | Limiting deviation |
| --- | --- |
| $x=1$ | $G(1)=0$ |
| $1<x<8/7$ | $\frac{x-1}{2x}(1-x/4)\le G(x)\le\frac{x-1}{2x}(3-2x)$ |
| $8/7\le x\le4/3$ | $G(x)=\frac{x-1}{2x}(1-x/4)$ |
| $4/3\le x\le2$ | $G(x)=\frac{x-1}{2x}(2-x)$ |

Section 5 gives finite approximations of arbitrary accuracy for rational $x$. It optimizes the local value of observing a subset of bits and mixes at most two tree sizes. A twelve-leaf construction improves the upper bound strictly throughout $1<x<4/3$. Its repeated bit is essential. The [exact calculation](code/phase.py) verifies the two endpoints by projecting all 512 subsets of the nine-bit truth table and independently by 50 comparisons of conditional laws. Splitting the shared bit makes a required bound of one fail with value $11/7$.

## The learning reduction

At $N=q^3$ for a power of two $q$, replace one private selector by an arbitrary target multiplied by a fresh independent sign. The new target is balanced with at most $N$ leaves. It uses at least $N-q^2-q+1$ relevant variables and has the optimal order of simultaneous error. Every adaptive query takes at most one original membership query. Restricting an output tree to that address, freezing all auxiliary bits uniformly and undoing the sign gives the decoder. At tolerance $\rho$ on the original target, two independent learner attempts and $4\lceil1/\rho\rceil$ validation labels suffice for success at least $47/64$.

This reduces [Blanc, Lange, Qiao and Tan’s unrestricted problem](https://proceedings.mlr.press/v178/open-problem-blanc22a.html) to the promised family. For any sufficiently large $N$, there is also a polynomial construction within $O(\log\log N/\log N)$ of $e_N$. At normalized dimensions $1$ and $[8/7,2)$ this improves to $O(N^{-1/3})$.

The final corollaries combine the embedding with the [direct SAT reduction](../direct/). Under [Li’s Hypothesis 2.14 at rate 3/4](https://hexagonmath.org/pdf/2610.00613v2#page=11) the barrier persists on every fixed rational sequence $N=\lfloor\alpha 2^j\rfloor$ with $1\le\alpha<2$. One may provide three exact algebraic expansions of polynomial total length and allow affine partitions as output. At the cubic powers the three degrees can all be exactly $\log_2 N$. For affine cells the Walsh expansion lets us fix auxiliary bits deterministically by comparing conditional errors. This use of coordinate restriction need not work for arbitrary nonlinear graphs. The [logarithmic-depth paper](../log-depth/) gives the additional promise of a realizing tree of depth $\log_2 N$ at the cubic powers. The learning accuracy is still $1/N$. Constant error could ignore the embedded address entirely.

## Reproduction and scope

From this directory use Python 3.10 or newer. The checks need only the standard library and keep their assertions active under optimized Python.

~~~sh
python3 -BO code/check.py
python3 -BO code/shape.py
python3 -BO code/bias.py
python3 -BO code/phase.py
python3 -B package_preprint.py
~~~

The last command requires pdfLaTeX with amsart, amssymb, hyperref and microtype. It compiles two clean extractions of the one-file source bundle with three passes each and checks the logs and PDF byte equality. Alternatively extract the archive and run pdfLaTeX three times.

| Checked record | Finite coverage |
| --- | --- |
| [Selectors, pruning and decoding](code/checks.json) | Two best-approximation algorithms on all functions through three bits. All 6,918 ordered binary shapes through ten leaves, 59,279 stopping budgets, 288 reduced signed trees and dimensions 2 through 8,192. The selector recursion covers 32,906 subsets. |
| [Two factors and query access](code/checks.json) | Shared, private and adaptive prefixes through 1,024 paths, exact isolation counts for $h=6,\ldots,18$ and 108 centering tests. The 512-bit example uses 510 leaves and 128 original calls for 8,192 adaptive queries. Its error is $1/512$ and two different ways of freezing a dummy bit give errors $1/2$ and zero. |
| [Coordinate reuse and rounding](code/shape.json) | A pruning algorithm on 9,692 realizable truth tables through five variables, a 13-bit example requiring five rounds of adding branches, a small exact table and 2,817 dimensions |
| [Biased products](code/bias.json) | 20,375 products with 61,125 choices of the distinguished factor. In 2,502 cases the linear approximation falls below the negative bias. The record also includes 4,160 checks of validation bounds. |
| [Twelve-leaf construction](code/phase.json) | All projections and the reduced table, a failed variant with independent bits, 4,655 rational inputs to the bounds and the earlier fourteen-leaf comparison over 8,192 subsets |

The [clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/49488072601/job/152347627060) rebuilt the certificates and replayed the Lean proofs. See the [shared reproduction commands](../direct/verification.md#reproduction). [Profile.Private.cubic](../barrier/lean/Profile/Cubic.lean) proves the finite transfer at $N=q^3$, including the dimension, existence of the allocation, balance, leaf bound and success count. It needs the learner guarantee only on the constructed target. [Profile.decode_two](../barrier/lean/Profile/Lift.lean) and the [selection argument](../barrier/lean/Profile/Selection.lean) handle restrictions and uniform validation. The analytic estimates, relevance counts, running times and hardness consequences are paper proofs.

## Prior work and contributions

[Wang’s work](../prior/) already supplies a conditional obstruction for arbitrary targets in the uniform model. The profile theorem and the transfer to nearly extremal profiles have their own proofs.

The [earlier paper, Section 7](../barrier/uniform-learning.pdf) supplied the single-junta bound and a family with simultaneous error $O(n^{-1/4})$ at squares of powers of two. For related uses of addressing and disjoint partitions see [Atici and Servedio](https://arxiv.org/abs/0707.3479) and [Bogdanov and Wang](https://doi.org/10.4230/LIPIcs.ITCS.2020.37). The [literature check](../direct/literature.md) found no earlier matching theorem. Priority remains unverified.

Nazeeh Abdul-Hadi directed the investigation of the unrestricted-target reduction and specified the learning model, verification and publication goals. Codex developed the minimax arguments, prepared the manuscript, formalized the finite transfer and implemented the checks. Independent AI reviews contributed the clipped approximation for biased products, a fourteen-leaf example and the small-dimension extension. A subsequent review independently checked the stronger twelve-leaf argument and its learning consequences. These reviews were internal. See the [verification and contribution record](../direct/verification.md#review-and-contributions).
