# Arc reversal and the number of directed cycles in tournaments

[Paper](dense-cuts.pdf) · [LaTeX](dense-cuts.tex) · [Source and computation archive](dense-cuts-arxiv.tar.gz) · [Order twelve](twelve.md) · [Basin tests](basin-cuts.md) · [Lean scope](lean/dense/README.md)

**Partial result, 12 December 2026.** The unrestricted question remains open. We found no tournament counterexample. In particular, an example on which a specified reversal fails is only an obstruction to the proposed way of choosing the arc.

In an $n$-vertex tournament write $C(T)$ for the sum over lengths 3 through $n$ of the numbers of simple directed cycles. Count each cycle once up to rotation. If $i\to j$ is an arc, let $T^e$ reverse it alone, let $\Delta_e=C(T^e)-C(T)$ and let $P(i,j)$ count simple directed paths from $i$ to $j$, including the direct arc. Deleting the marked step fixes the rotation and gives
$$
\Delta_e=P(i,j)-1-P(j,i).
$$
A successful reversal has $\Delta_e<0$. The argument applies separately to each cyclic strong component since all arcs between components point forward in a common order.

The [companion paper](unbounded-shores.md) proves that in a counterexample every large induced part $D$ of order $h$ with $b(D)\ge a h^2$ for fixed $a>0$ requires linearly many vertex-disjoint returns of length two or three and at least $\max\{c_a h^{3/2},h^2\exp(-C_a n/h)\}$ boundary arcs each way. The exterior can be arbitrarily large.

The [transitive chain paper](chain-packing.md) refines Section 12. It proves an explicit bound depending on the distances to exceptional chain incidences and removes the logarithmic factor when both ends of every backward arc lie among the deleted vertices.

## What would a counterexample have to look like?

Write $b(T)$ for the minimum number of backward arcs over all linear orders and $k(T)$ for the fewest vertices whose deletion leaves a transitive tournament. Theorems 11.1 and 12.1 give, along any sequence of strong counterexamples of increasing order,
$$
 b(T)>n/20,\qquad b(T)=o(n^2),\qquad n\le 8k(T)^2-6k(T)+1 .
$$
The upper bound is uniform over all tournaments at a fixed positive distance from transitivity. It requires no decomposition into modules. Both the minimum indegree and minimum outdegree must be sublinear along such a sequence. In a strong **prime** tournament $n\le4b(T)-1$ already follows by looking at the endpoints of backward arcs. Both extreme vertices must be endpoints, and two adjacent nonendpoints would be a module.

A smallest counterexample would have at least **13 vertices** and minimum semidegree at least four. It would stay strong after any two vertex deletions and have no nontransitive module of order at most nine. See the [degree argument](minimum-neighborhood.md), [two-vertex separators](separator-two-complete.md), [module computation](module-bound.md) and [finite proof](twelve.md). Theorem 9.4 also rules out sufficiently large modules of sufficiently small relative degree variation.

The main unresolved case has **subquadratic feedback arc number**. In the proof of Theorem 11.1, order by increasing indegree and plot the numbers of arcs entering each prefix, divided by $n^2$. A positive interval of a limiting function yields a linear-sized part with sparse boundary and large internal cuts. If the limit vanishes everywhere, that step supplies no part. The finite sufficient conditions below still allow backward arcs concentrated on relatively few vertices. The asymptotic proof gives no effective bound on the first possible exceptional order. It does not reduce the entire problem to a finite computation.

## Guide to the proofs

| Result | Hypotheses and conclusion |
| --- | --- |
| Theorem 1.1 | A large induced subtournament $H$ with both directions of every cut of density at least a fixed $\delta>0$ has an internal decreasing reversal in the ambient tournament if it admits at most $c_\delta\sqrt{|H|}$ independent excursions in the sense of Section 1. |
| Theorem 7.1 | In a sufficiently large tournament with that cut density, **every** maximizing arc for the diagonal scaling quotient decreases all upper tails of cycle lengths, including the total and the Hamiltonian count. |
| Theorem 8.1 | In large regular tournaments every arc decreases each individual length at least $\log_{\pi/2} n+8$. In the regular clockwise tournaments the mean change is positive at lengths congruent to 2 modulo 4 from 6 through $\log_{\pi/2} n-1$. Thus the leading constant is sharp. |
| Theorems 9.3 and 9.4 | In large regular modules every arc decreases the total in every ambient tournament, and every upper tail in any strong ambient tournament. For degrees within $\epsilon n$ of regularity in a module of order $n$ sufficiently large, one arc works in every such exterior. |
| Theorems 10.1 and 11.1 | Control of cycles passing through a large part between two sparse cuts yields descent whenever $b(T)\ge an^2$, for each fixed $a>0$ at sufficiently large order. |
| Theorem 12.1 | The explicit sparse-order bounds above hold without an order threshold. When all backward arcs have both ends among $k$ vertices and $m=n-k>0$, a strong counterexample also satisfies $m<6k\sum_{i=1}^m 1/i$. |
| Theorem 13.1 | If deleting $k\ge3$ vertices leaves $A\to B$ and each deleted vertex beats at least $3k-3$ in $A$ and loses to at least $3k-3$ in $B$, the sum of changes over these two sets of boundary arcs is at most minus their combined size. |
| Theorems 14.1 and 14.2 | If $q>0$ backward arcs across a cut have maximum bipartite degree $d$ and $q\ge324d^2$, their total change is negative. Even after $r$ arbitrary vertices have been set aside, $q\ge5120(d+r)^2$ suffices for total change at most $-q$ on those arcs in the original tournament. |
| Theorems 15.2 and 16.1 | Exact finite comparisons prove the assertion through order twelve, and prove descent for arbitrary strong completions of two specified separator configurations. |
| Theorem 16.3 | In an explicit prime family a single reversal can increase the total with log quotient growing at least linearly and within $2\log n+O(1)$ of the maximum log quotient. This distinguishes exact maximization from a relative approximation on the logarithmic scale. |

An upper tail at $L$ counts every length from $L$ through the order. A common strict decrease in all tails need not imply strict decrease at each length. Also, the mean assertions on a set of arcs concern a sum of changes from **separate** single reversals.

### What the basin tests show

For a strong tournament scale $I+2A_T$ to have row and column sums one by positive factors $a_i,b_i$. Set $t_i=a_i/b_i$. The arc quotient is $t_i/t_j$ on $i\to j$. On both saved prime tournaments exactly six arcs maximize it. All six strictly decrease **every individual length**. This finite sign follows from the separator calculation, independently of the asymptotic result. The rational error certificate and the exterior-word argument are given in [the basin proof](basin-cuts.md).

| Order | Original total | Each root-triangle change | Maximizer tested | Total after |
| ---: | ---: | ---: | --- | ---: |
| 18 | 188,912,652 | +5,213 | $0\to4$ | 130,964,131 |
| 27 | 190,993,844,628,354 | +60,139,915 | $0\to7$ | 146,698,461,879,967 |

At order 27 the three pivots also satisfy Theorem 13.1 at two splits. At the 12/12 split the sum of 42 boundary changes is $-1{,}058{,}144{,}796{,}914{,}271$. The 18-vertex instance has too few neighbors on one side for that theorem. Neither small order can satisfy the dispersed-cut numerical bounds, since $q\le d\lfloor n/2\rfloor$. The [selection controls](selection-check.txt) give the actual prefix ratios and sums with and without the three pivot labels in the cut. All changes are measured in the full tournament.

The same controls exhibit a quotient greater than two at an increasing arc of a strong tournament on twelve vertices. The [prime family](near-maximum.txt) shows that no fixed lower bound on the quotient suffices. These are failures of stronger selection rules. At a genuine maximum in the five-vertex regular tournament, the Hamiltonian count can stay equal even though the total decreases. The order qualification in Theorem 7.1 matters.

## Reproduction and scope

To compile the paper, run the following from this directory with Python 3.12 or later and Tectonic. For XeLaTeX, pass `--engine xelatex`.

~~~sh
python3 -B dense-bundle.py
tar -tzf dense-cuts-arxiv.tar.gz
~~~

The [builder](dense-bundle.py) generates a fixed-order source archive with normalized timestamps, extracts into a fresh directory, compares the bytes, and compiles the extracted TeX with the bibliography in the file. It checks the final log before installing the PDF. The source bundle contains one top-level document, arXiv compiler metadata, and a self-contained ancillary directory. The revised archive at [5494c62](https://github.com/nazeeh111/open-mathematics/commit/5494c62874a2688121f8e3ae85b5cb670c40dfe9) rebuilt with Tectonic 0.17 in offline mode with a local bundle. All 69 pages of the published PDF were inspected visually. The local rebuild had some different line and page breaks. No arXiv submission has been made.

For a full computational replay from the archive, use an empty working directory, extract the archive, then run

~~~sh
cd anc
sh dense-replay.sh full
~~~

The same [script](dense-replay.sh) works directly in this directory. Use Python 3.10 or later and a C++17 compiler supporting unsigned 128-bit integers. Without the argument the script omits the full twelve-vertex optimization, runs a sparse control and checks the saved transcript. Keep assertions enabled. It leaves regenerated outputs in a fresh local directory and compares each to the included transcript.

| Files | Independent checks and limitations |
| --- | --- |
| [smaller.cpp](smaller.cpp), [twelve.cpp](twelve.cpp), [twelve-audit.py](twelve-audit.py) | Literal marked attachments through eleven. At twelve, 3,231,955,564 grouped comparisons cover 138,049,095,732,495,360 labelled marked completions. A separate score recurrence checks the masses. Direct counts check the original and reversed totals at all fourteen maxima. [Proof and sharp examples](twelve.md) |
| [basin-cuts.cpp](basin-cuts.cpp), [basin-lengths.py](basin-lengths.py), [dense-cuts.py](dense-cuts.py) | Direct cycle enumeration and marked paths agree on the finite word table. The length calculation uses the original tournaments, with exact integers. Scaling order is certified by rational inequalities and automorphisms. [Table](basin-cuts.txt) · [Length counts](basin-lengths.txt) · [Rankings](dense-cuts.txt) |
| [separator-transfer.py](separator-transfer.py), [chain-moves.cpp](chain-moves.cpp) | Check the transfer inequalities and actual signs on the saved separators and small cut instances. [Separator transcript](separator-transfer.txt) · [Chain transcript](chain-moves.txt) |
| [cut-records.cpp](cut-records.cpp), [exception-records.py](exception-records.py) | Check the digon correction, path splitting, order changes and growth at finite sizes. A marked assignment for a matching of size 250,880 tests the reinsertion construction, without counting all cycles there. [Ordinary cuts](cut-records.txt) · [Exceptional vertices](exception-records.txt) |
| [dense-cuts-spectral.py](dense-cuts-spectral.py), [length-certificate.py](length-certificate.py) | Exact small-order checks of signs in the scaling derivative and of the polynomial and path-marking identities on 55 marked arcs. These check the identities without providing a numerical threshold for the limit theorems. [Spectral transcript](dense-cuts-spectral.txt) · [Coefficients](length-certificate.txt) |
| [selection-check.py](selection-check.py), [near-maximum.py](near-maximum.py) | Test the limitations of the selection rules. Pair closure checks primeness of examples, and direct cycle recounts at orders 12 and 16 check the sign independently of the construction. |

[Lean 4](lean/dense/README.md) proves the path-to-cycle bridge for the concrete statement, the existence theorem for a triangle-free backward order, the matching-cut case, and the listed algebraic and counting implications. The [axiom reports](lean/dense/axioms.txt) cover the original 21 declarations and nineteen more for the three subsequent papers, including two [cycle constructions](lean/dense/Splice.lean) for [long backward arcs](long-arcs.md). They list only the standard logical axioms. The analytic estimates, general combinatorial transfers, and large enumeration are written or computer-assisted proofs outside that formalization.

## Prior results and status search

The [Open Problem Garden statement](https://www.openproblemgarden.org/op/adams_conjecture) and [public Lean target](https://lefttosolve.com/p/opg-adams-conjecture) agree on the tournament restriction. On 12 December 2026 the latter still listed the exact question open. [Thomassen (2023)](https://doi.org/10.1016/j.jctb.2023.01.005) disproved the assertion for oriented graphs. The [construction](https://backend.orbit.dtu.dk/ws/files/308267535/Adam_final_.pdf) leaves nonadjacent pairs. His introduction singles out the tournament case. The [graph-conjectures tracker](https://graph-theory-ai.github.io/graph-conjectures/op/OPG_adam_arc_reversal_fewer_cycles/) distinguishes these two scopes. A [broader claimed argument, Section 2.237](https://www.jstage.jst.go.jp/article/jsaisigtwo/2025/AGI-031/2025_01/_pdf/-char/ja#page=58), gives neither a justified contraction reduction nor a comparison of cycle counts after lifting a reversal. Its general formulation conflicts with Thomassen's examples.

The public [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/196615) and [R3.H1 proof](https://github.com/lefttosolve2/open-math-agents/pull/257394) by @zaileron settle arc-connectivity three in that reduction. The remaining [R3.H2](https://lefttosolve.com/p/opg-adams-conjecture.R3.H2) asks for the nontransitive case with every proper nonempty set having at least four outgoing arcs. The merged H1 proof was checked with the original statement definitions and no admitted root theorem. The open [regular-case reduction thread](https://github.com/lefttosolve2/open-math-agents/pull/252015) is also not a complete proof. The [empty-tournament issue in R2](https://github.com/lefttosolve2/open-math-agents/issues/194182) concerns a subsidiary formulation.

The analytic argument uses the permanent and Hamiltonian-cycle method of [Divoux and Wang](https://arxiv.org/abs/2610.23755), with a complex perturbation, omission estimates and a single-pair derivative here. The large-scale argument uses [Kühn and Osthus, Lemma 6.1](https://web.mat.bham.ac.uk/D.Kuehn/kellyapplication12.pdf#page=26). The paper gives full bibliographic details. Checks included the repository's branch histories and [prior problem revision](https://github.com/nazeeh111/open-mathematics/tree/648383b85ee891893b2fbbe24bac45e4af24f5b7/problems/adams-tournaments), public proof and reduction files, and searches of arXiv, MathOverflow and web literature for tournament reversal, total cycle counts, the regular length threshold, modules and distance from transitivity. No earlier resolution or match for the combined new reductions was located in those searches. These searches cannot guarantee priority.

## Contributions and checks

Nazeeh Abdul-Hadi selected the problem, directed the continuation of the investigation and specified the all-length convention, prime and basin tests, independent audit and release requirements. Codex developed the new arguments, programs, Lean extensions and manuscript. Earlier work is identified in the paper. The borrowed Lean definitions and path lemmas are separately credited and licensed.

Fresh Codex reviewers checked the analytic estimates, block extraction, grammar of cyclic words, coefficient signs, finite optimization, separator transfers, and the prime limitation independently. Review led to a corrected rectangle threshold, corrected linearization signs, a uniform bound on additional frozen positions and the matching lower bound on the log-ratio gap. In addition to the full replay, one reviewer tested every feasible attachment on the 13 distinct extremal bases under undefined-behavior checks. An independent Burnside calculation reproduced the smaller-order case counts and all fourteen labelled masses. Another reviewer enumerated 165,580 positive cuts at orders four through six. These are internal checks. The work has not undergone journal peer review.
