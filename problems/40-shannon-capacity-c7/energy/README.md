# A one-parameter entropy criterion for strictness of the Lovász bound

[Paper](main.pdf) · [LaTeX](main.tex) · [Source bundle](arxiv.tar.gz) · [Rational tests](check.py)

**Conditional upper bound.** The entropy criterion is proved. Its hypothesis is open for $C_7$, so the unconditional upper bound remains $\vartheta=7\cos(\pi/7)/(1+\cos(\pi/7))$.

Let $u=1/(2\cos(\pi/7))$, let $A$ be the adjacency matrix of the seven-cycle and put $K_z=(I+zA)^{\otimes n}$. For a probability distribution $p$ on length-$n$ words use the energy $E_s(p)=p^\top K_s p$ and the minimum $m_n(s)=\min_p E_s(p)$. All logarithms are natural.

Suppose that at **one** fixed $u<s\le 1$ there is a sequence of lengths tending to infinity with distributions $p$ satisfying

```math
\frac1n\log\frac{E_s(p)}{m_n(s)}\to0,\qquad
\limsup\frac{H(p)+\log E_s(p)}{n}\ge c>0.
```

Then for every $0<t<u$,

```math
\log\frac{\vartheta}{\Theta(C_7)}
\ge \frac{\log(s/u)}{\log(s/t)}\big(c-\log(1+2t)\big).
```

The right side is positive for sufficiently small $t$. The [one-parameter proposal](https://github.com/Casey-allard/shannon/blob/363fcdf0ca37c87b65b4e632828847cf85b9c6aa/research/c7_discovery_lab/BEST_BET.md) and the [analysis of the derivative approach](https://github.com/Casey-allard/shannon/blob/363fcdf0ca37c87b65b4e632828847cf85b9c6aa/research/operation_c7_crash/phase1/itgap-proof/README.md) are due to Casey-allard. A finite matrix interpolation argument proves this implication without a curvature premise.

If the capacity equals the Lovász number, then for every such sequence of near-minimizers the information per coordinate concentrates exponentially around $\log\vartheta$. The paper proves sharp Rényi orders and upper-tail constants, uniform as $s$ decreases to $u$, for equality graphs that include the five-cycle. These sharpness examples concern near-minimizers and do not address all optimality conditions for exact minimizers.

## Reproduce

From this directory run `python3 -IB check.py` with Python 3.11 or newer. It checks the numerical example, three powers of the five-word pentagon code, and 120 rational tests of the moment inequality including 24 stationary laws. The full implications are proved in the paper.

From the enclosing problem directory run `python3 -B package.py energy`. The script builds the PDF from a clean extraction of the archive. To check the extracted bundle separately, run `python3 -IB anc/check.py` and compile `main.tex` with pdfLaTeX three times.

The [Lean sources](../lean/) check finite algebra over natural numbers. The following commands use the [pinned distribution](../lean/lean-toolchain) from the `lean` directory.

```sh
set -e
out="$PWD/../.work/energy-lean"
mkdir -p "$out"
export LEAN_PATH="$out"
for m in Mean Holder Interpolation Renyi
do
  lean -j1 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
  (cd "$out" && leanchecker -v "$m")
done
```

[Holder.lean](../lean/Holder.lean) proves Hölder's inequality at rational weights with powers cleared, using a discrete arithmetic-geometric mean inequality. [Interpolation.lean](../lean/Interpolation.lean) proves the symmetric quadratic estimate and the finite interpolation step, conditional on explicit matrix and vector estimates. [Renyi.lean](../lean/Renyi.lean) gives a direct proof of the two finite moment comparisons. For $\lambda=k/(k+l)$ write $Z=\sum_i z_i$. From the entrywise, row-sum and quadratic hypotheses it proves

```math
 b^{k+l} Z^{2k+l}\le E^k R^l\quad\text{if}\quad z_i^{2k+l}\le p_i^{2k},
 \qquad
 (b Z)^{k+l}\le E^k R^l\quad\text{if}\quad z_i^{k+l}\le p_i^k
```

where $E$ in the first comparison is the energy, and in the second comparison is any upper bound on the support potentials. The proof works for arrays of natural numbers satisfying the displayed hypotheses after clearing powers. It uses symmetric sums over ordered pairs to avoid square roots.

The kernel replays use only the standard principles `propext`, `Classical.choice` and `Quot.sound`. The real powers, logarithms, asymptotic statements and examples are outside this formalization.

OpenAI Codex contributed to the proof, implementation and writing. A separate Codex review suggested the disjoint five-cycle example used to prove sharpness and rechecked the generalized construction. No human peer review is claimed.
