# Row distances in Latin squares and equidistant sets on a torus

[Paper](phases.pdf) · [LaTeX](phases.tex) · [Source bundle with verifiers](phases-arxiv.zip) · [Lean statements](lean/PhaseCheck.lean) · [Imbalance project](../) · [Research plan](../../../RESEARCH_PLAN.md#m30)

**Partial results, December 2026.** The unrestricted question in [Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) remains open. For $n\equiv1\pmod3$, exact attainment is equivalent to every distance being $a$ or $a+2$, with $a=(n(n+1)-2)/3$. This includes the order-one square. The [earlier certificates](../lean/Acceptance.lean) cover every eligible order through 85 and order 97. The first remaining order in this record is 88.

## Results

Write $E_{\max}=\max_{i\ne j}|D(i,j)-n(n+1)/3|$ for the largest error of any pair. Distances use ordinary positions. The constructions allow noncirculant tables.

- [Three folded blocks](trios.tex) give $E_{\max}\ll n$ at every order $n=(3p-1)/2$ for an odd prime $p$. All these orders are eligible. More generally, for sufficiently large $p$ and $0\le s\le\log p/(10\log\log p)$, the bound is $O((1+s)n)$ at $3(p-1)/2+s$. The proof synchronizes several disjoint transversals.
- [Phase blocks](blocks.tex) give $E_{\max}\ll(k+s)n$ at $k(p-1)+s$ where $k=(h^2/2)\prod_{\ell\mid h}(1-\ell^{-2})$ with the product over primes. Here $h\ge3$, $p$ is an odd prime and $0\le s\le(p-1)/2$, with $s=0$ required when $h=3,4,6$.
- [Equidistant sets](torus.tex) for the sum of the functions $J(x)=\{x\}(1-\{x\})$ have at most $\pi^2 k/3$ points at separation $k/6$ in dimension $k$. The asymptotic upper ratio is sharp. Theorem 4.2 classifies every finite subgroup with this separation. The rectangular block model in Proposition 5.1 has sharp infimum $6/\pi^2$ for its aspect ratio.
- [Prefix counts](limits.tex) force $I\ge((g-1)/(3g)-o(1))n^3$ in these constructions for a fixed number $g>1$ of groups and $s=o(\sqrt n)$. [Adding a row](extension.tex) to a single shifted Williams table also has an obstruction under the movement hypothesis in (7.1).
- [A two-row exchange](switch.tex) at $n=p-1$ raises the maximum error from $O(n)$ to $\Omega(n^2)$ while changing total imbalance by only $O(n^2\log n)$ out of $\Theta(n^2\log^2 n)$. The new distance matrix has no transitive group of row symmetries.

**Gap.** Exact attainment requires $E_{\max}\le4/3$. At order 88 the three-block and phase examples have $3E_{\max}=680$ and $328$ respectively. They miss the window on 3,751 and 3,784 of the 3,828 pairs. No nonexistence claim for arbitrary Latin squares follows.

## Verification

The [archive instructions](ancillary.txt) give commands from a clean extraction. The 20-page PDF was compiled three times from the archive with pdfLaTeX and all pages were inspected as rendered. The Python checks were run in the source tree and from the extracted archive with matching output. Keep assertions enabled.

| Check | Scope |
| --- | --- |
| [Common checks](checks/latin.py) | Inverse positions, both Latin conditions, empty prolongation, overlapping-transversal rejection, integer distance and prefix identities |
| [Fold and projection checks](checks/fourier.py) | 39,769 folded comparisons, rational bounds in Lemma 7.2, 510 numerical projection tests |
| [Integer decomposition](checks/packing.py) | Marginals and signed integer corrections through dimension five |
| [Triple construction](checks/triples.py) | Full tables at 4, 10, 16, 47, 88, 91 and 100. Only the selected 9,009 and 393,216 cells at $p=2003$ and $65537$ |
| [Phase construction](checks/phase.py) | 18 tables including rectangles, 72,981 pairs and the unextended progression count |
| [Character calculations](checks/characters.py) | 16,918 character lists and 5,497 nonzero group elements for $3\le h\le25$ |
| [Exchange](checks/exchange.py) | Actual ranks at all 44 primes from 5 through 199. Independent full pair sums through 73 |

Lean uses 4.19.0 and [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The 40 dependency reports include shared foundations. They use only `propext`, `Classical.choice` and `Quot.sound`, with no admissions, new axioms or native decision procedure.

- [Balance](../lean/Balance.lean) and [Equality](../lean/Equality.lean) include the lower bound, both implications of the distance criterion and the degree of the larger-distance graph.
- [Prolong](lean/Prolong.lean) proves the simultaneous extension on any disjoint transversal system, including the empty system. [TripleSelection](lean/TripleSelection.lean) and [OffsetRows](lean/OffsetRows.lean) derive such systems from explicit hypotheses.
- [Mixing](lean/Mixing.lean) proves the arithmetic of the folded comparisons including coincident slopes, with the indicated reindexing hypotheses. [TwoModes](lean/TwoModes.lean) proves finite inequalities assuming the stated quadratic and moment bounds.
- [FlatGap](lean/FlatGap.lean) proves the scaled prefix identity for arbitrary Latin layouts. [Exchange](lean/Exchange.lean) proves Latin preservation, conservation of the two distances in sum, and the gain from crossing intervals.

The character sums, analytic estimates, classification and full construction theorems remain paper proofs. The independent automated reviews covered portions of the argument. The manuscript has not been peer reviewed.

## Credits and integrity

Nazeeh Abdul-Hadi is the manuscript author. OpenAI Codex assisted with the research, proofs, writing, computations, Lean and checking. Separate automated readers suggested the two-row exchange and the rectangular progression count. The construction builds on work of Le Bras, Perrault and Gomes and on the shifted Williams permutations. The [references](references.tex) give sources and previous work, including contributions by Trlstanc and collaborators and retiredrats.

The [packager](package.py) assembles the TeX and ancillary files from this checkout. SHA-256 values for this release are below.

```text
fc6e185e24ec0a082bdc5d275c12348ec0ad3fecb2b9afc3699a48cabb100aa8  phases.pdf
0079deb0f73a129db3a6defea0098c7e9685ed7d640ee9732bdf08dfcfeecf5a  phases-arxiv.zip
```
