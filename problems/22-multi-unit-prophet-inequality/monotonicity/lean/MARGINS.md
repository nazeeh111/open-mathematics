# Finite reduction and the two numerical computations

This is a Lean supplement to [Section 9 of the uniform lower bound](../../uniform-lower-bound/reach.pdf). The infimum at each horizon is taken separately. A policy knows its nonnegative law of finite positive mean. The reward is the expected sum of its selections and the benchmark is the expected sum of the largest $k$ draws. The formal definition uses the product measure and measurable decisions based on prefixes.

## A finite set

For integers $1\le k\le n$, let $n$ be the shorter horizon and let $M=n+1-k$. The [direct application](CheckMargins.lean) proves the original weak comparison equivalent to its restriction to the following set of pairs $(M,k)$.

$$
\begin{gathered}
13\le M<125000,\quad 5\le k<44M,\quad kM<2500(k+M),\\
k<8M\quad\text{or}\quad (M<57\ \text{and}\ k<8M+640).
\end{gathered}
$$

There are exactly **373,891,935** such pairs. The [kernel calculation](Prophet58/MarginCount.lean) sums the lengths of the integer intervals at each rejection budget. [MarginWindow](Prophet58/MarginWindow.lean) establishes strict decrease outside the set. It proves the maximum capacity is 22,495 and the maximum longer horizon is 127,550, with both endpoints attained. The latter maximum concerns the specified set. It gives a sufficient horizon for the comparison independently of the two numerical computations in the paper.

## Consequences of a cost error

Write $D=\sqrt{kM/(k+M)}$, $r=v_{k,n+1}$, and let $Z$ denote the deletion cost on a calibrated tree for the longer horizon. The [generator](make_margins.py) encodes the paired outputs of the paper’s two computations. There are 21,118 rectangles and 58 regions. For each eligible entry the larger of the two reported costs gives a proposed bound $b$ in the units of $Z$, with the region amount multiplied by $D$.

Lean checks the index domains, coverage and comparison with the loss allowance. [MarginError](Prophet58/MarginError.lean) keeps both signs of the net gain when passing to the shorter infimum. [MarginGuard](Prophet58/MarginGuard.lean) proves that $v_{k,n}\le r$ would require

$$
Z>b+D/400+kM(r/v_{k,n}-1)
$$

for $k,M\ge4$, every calibrated tree and every bound satisfying the allowance. This estimate uses the policy that takes the first $k$ draws.

[MarginComplete](Prophet58/MarginComplete.lean) gives alternatives for the ordinary and independently seeded values. Failure of the quantitative bound in the paper implies a recorded excess and rules out a local certificate. Failure of strict decrease implies the stronger error above and membership in the finite set. The [rectangular test](Prophet58/MarginGrid.lean) uses samples and a menu of charges. The [regional test](Prophet58/MarginProfile.lean) uses piecewise quadratic functions and inequalities for all real inputs in specified intervals.

The library uses separate existential statements for the excess and the rejected test. The application adds `direct_box` and `direct_area`. Each fixes a single rectangle or region with passing scalar checks and a budget pair in its domain. For that same entry, failure of the quantitative gap excludes the local witness and forces every calibration above its price. A nondecrease gives the stronger error formula for that price. The claim requires no uniqueness of the covering element.

**Verification boundary.** These are unconditional disjunctions in Lean. The kernel does not prove that a suitable local witness exists for every input or that each reported cost bounds $Z$. The mathematical proof uses the [two arithmetic replays](../../uniform-lower-bound/review.md) for those cost bounds. A successful source comparison checks the translation of their outputs. The tests here do not rerun the two arithmetic proofs.

## Reproduction

From this directory, with the pinned Lean version and Lake dependencies, run

```sh
python3 -I -B make_margins.py check
python3 -I -B verify_margins.py --sources
lake build Prophet58.MarginComplete
python3 -I -B verify_margins.py
python3 -I -B test_margins.py
```

The [application transcript](../verified/margins.txt) includes five direct statements and 133 library results. The checker binds the application, the 588 local modules it imports and the project metadata. It accepts only propositional extensionality, classical choice and quotient soundness. The [negative controls](../verified/margin-controls.txt) use in-memory changes to the data, application and recorded reports.

The assembled replay used the six original inputs, 543 matching prerequisite builds and the pinned Mathlib dependencies. It rebuilt the other prerequisite and all 44 new proof modules. The generator, source inventory, 138 dependency reports and negative controls matched the project run.
