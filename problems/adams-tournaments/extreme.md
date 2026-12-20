# Vertices without a decreasing incident reversal

[Article](extreme.pdf) · [LaTeX](extreme.tex) · [Source, data and checks](extreme-arxiv.tar.gz) · [Open status and contributions](reversal-status.md)

**Partial result, 20 December 2026.** Call a vertex stable if reversing any incident arc preserves or increases the total of all simple directed cycles, counted once up to rotation. The examples have decreasing arcs elsewhere.

## How many vertices can be stable?

For sufficiently large order $n$ and $256\le D\le\epsilon n$ with a sufficiently small absolute $\epsilon>0$, consider prime tournaments with outdegrees in an interval of length at most $D$. The maximum number of stable vertices lies between

$$\frac{D-11}{4}\qquad\text{and}\qquad1+\left\lfloor\frac D2\right\rfloor.$$

The upper bound counts even the vertices at which no single reversal decreases **every** upper tail of cycle lengths. In the [lower-bound construction](extreme-family.py) the unique least and greatest scorers are both stable. Every reversal at a stable vertex strictly increases all the upper tails, including the total and Hamiltonian counts. The examples are strong, prime and self-converse. Every arc has a two-step shortcut. The proofs use the [single-pair derivative estimate](dense-cuts.pdf) and the [scaling linearization](score-gaps.pdf). There is no explicit order threshold. [Structural tests](extreme-family.txt) cover all eight order residues, before and after deleting the lowest pivot, and include integer matrix checks up to order 16,672. They supply no finite cycle sign at these orders.

## One prime tournament violating two proposed inequalities

The two hypotheses are [H1 and H2 by @marksbuild](https://github.com/lefttosolve2/open-math-agents/blob/845c71471d86718ba55e6a1ced9304c962b851b2/reductions/opg-adams-conjecture.R1.H2.R1.H2.R3.lean#L37-L61) in [pull request 326220](https://github.com/lefttosolve2/open-math-agents/pull/326220). Both concern the **same 19-vertex base** below with different markings. They require a predecessor inside the marking for every marked vertex. Let $X$ count paths from a mark to a mark, including the seven singletons, and $Y$ paths from a mark to an unmarked vertex. Interiors are unrestricted and vertices cannot repeat. Both would require $X-7-Y<0$.

Orient the consecutive blocks $0$–$8$, $9$–$11$, $12$–$18$ cyclically. In each block beat the next half of the other vertices cyclically in label order. Reverse $12\to7$ and $9\to12$. Equivalently the outgoing masks in label order are

```text
3614 3644 3704 3824 4064 4033 3971 7943 3599 517120 522240 520704 58239 115199 229887 459263 397823 274943 29183
```

| Condition | Marked labels | Marked scores | $X$ | $Y$ | $X-7-Y$ |
|---|---|---|---:|---:|---:|
| H1 | 0–6 | 7 at every mark | 255281499981 | 235363515441 | **19917984533** |
| H2 | 0–5 and 7 | 7 at six marks, 8 at label 7 | 249794929523 | 248800957918 | **993971598** |

Both also satisfy the additional quantitative predecessor condition of the [obstruction theorem](https://github.com/lefttosolve2/open-math-agents/blob/845c71471d86718ba55e6a1ced9304c962b851b2/reductions/opg-adams-conjecture.R1.H2.R1.H2.R3.lean#L934-L945). The [audit](extreme-audit.txt) gives witnesses. The conditional implication remains valid if proved. The false premises prevent using it to close the question. The earlier [order-20](min-pivot-search.md) and [order-32](minimum-neighborhood-four.md) examples already obstruct the respective hypotheses with nonprime bases.

Adjoin 19 beating exactly the marked labels. The last column of the first table is then the sum of the changes on reversing the seven outgoing arcs **separately**. In the first extension all seven increase the total, although two incoming reversals decrease it. In the second, $19\to7$ decreases the total by 11,346,103,509. [All masks and 551 reversal totals](extreme-count.txt) · [Direct recount](extreme-direct.txt)

| Tournament | Total | Decrease | Tie | Increase | After reversing $7\to12$ |
|---|---:|---:|---:|---:|---:|
| Base | 51719461437 | 103 | 0 | 68 | 40500161230 |
| First extension | 287082976878 | 101 | 0 | 89 | 223254828211 |
| Second extension | 300520419355 | 103 | 0 | 87 | 223516083517 |

All three are prime with vertex connectivity four. Theorem 4.1 also provides examples violating both inequalities on a common prime base at every sufficiently large order. Separate constructions for each hypothesis have only increasing incident reversals at a minimum pivot, with every marked score strictly above the required bound for H2.

## Reproduction and scope

Extract the source archive and follow `anc/README.txt` using C++17, Python 3.10 or newer and assertions enabled. For a full direct count in this directory use

```sh
set -e
c++ -O3 -std=c++17 extreme-direct.cpp -o direct
./direct < extreme-count.txt > direct.out
diff -u extreme-direct.txt direct.out
python3 -B extreme-audit.py > audit.out
diff -u extreme-audit.txt audit.out
```

* [Endpoint calculation](extreme-count.cpp) extends paths from each start and closes cycles only at their least label. The [second count](extreme-control.cpp) differentiates a largest-label cycle recurrence. It [checks every path column and total](extreme-control.txt).
* A separate Codex review reconstructed the three tournaments and ran a [direct count](extreme-direct.cpp) from scratch on each reversed graph. [The reconciliation](extreme-audit.py) checks all 551 rows, the marked sums and predecessor inequalities. It also tests every potential proper module and all vertex deletions through size four.
* A separate mathematical review checked the scaling argument using the earlier value and sparse derivative propositions, including the uniform error in the length threshold and the two markings on one base. These are internal checks. The analytic results have no external peer review or Lean proof.
* [Every pivot on both basin examples](extreme-basins.txt) was tested in both orientations using the [labelled reversal data](basin-cuts.md). No vertex is stable. At order 18 a minimum pivot has a source in its out-neighborhood. At order 27 every minimum pivot meets the H2 premises and gives a negative outgoing sum. All three reversals on the distinguished triangle increase the total in both examples.

[The builder](reversal-bundle.py) checks the archive members and compiles the extracted source with pdfLaTeX. To rebuild with Python 3.12 or newer run `python3 -B reversal-bundle.py extreme --work /tmp/adams-build`. All 12 pages were visually checked. No arXiv submission has been made.
