# Reversing one arc in a tournament with a large transitive subtournament

[Paper](chain-packing.pdf) · [LaTeX](chain-packing.tex) · [Source bundle and finite controls](chain-packing-arxiv.tar.gz) · [Lean 4](lean/dense/README.md) · [Earlier bounds](dense-cuts.md)

**Partial result, 12 December 2026.** Ádám’s tournament question is open. The test below concerns a single reversal in the original tournament. It counts every simple directed cycle of length at least three exactly once up to rotation. One can apply the test inside any nontrivial strong component.

## How the chain constrains a counterexample

Let $T$ be a strong tournament on $n=m+k\ge3$ vertices. Suppose deleting a set $X$ of $k$ vertices leaves a transitive chain $v_1,\ldots,v_m$ in forward order, $m\ge1$. Call members of $X$ pivots. Give $v_i$ coordinate $i-1/2$ and put a pivot $x$ at the integer $p(x)$ equal to the number of chain labels beating it. Define $\rho_x$ as the largest coordinate distance to a chain label whose arc to or from $x$ goes from higher to lower coordinate, with a minimum radius of one. Put $W=\sum_{x\in X}\rho_x$. Pairs of pivots do not enter $W$.

* **Theorem 1.1.** A counterexample must satisfy $m\le 65536\sqrt{kW}$ for every such deletion. In particular the bound is $o(k^2)$ if $W=o(k^3)$ as $k$ grows. This complements the [unconditional quadratic restriction](dense-cuts.md).
* **Theorem 2.1.** At a cut $t$ avoiding all coordinates with labels on each side, let $d_x=|p(x)-t|$. Among pivots let $D$ be the maximum of $\#\{x:d_x\le s\}/s$ over $s>0$, $U=\max_x\rho_x/d_x$ and $R=\#\{x:d_x\le 2\rho_x\}$. If $D(1+R+U)\le1/4096$, some backward crossing at this cut gives descent.
* **Theorem 5.1.** If both endpoints of every backward arc in a linear order belong to $X$, then $n\ge 11k$ suffices for descent. This removes the previous logarithmic factor. In this special case primeness alone already forces $m\le k-1$, since two adjacent nonpivots in the full order would form a module.

The constants are explicit sufficient bounds. We make no claim of optimality.

### Why the result reaches prime tournaments

Proposition 6.1 allows errors in the chain incidences. It constructs strong prime tournaments with $k=q^3$ pivots, $m=q^5$ chain labels and $W=k(q^3-2)/2$ for sufficiently large even $q$. The pivots are the unique minimum deletion set. The ratio $m/\sqrt{kW}$ tends to infinity while $m/k^2$ tends to zero. Every arc has a two-step shortcut and the minimum semidegree tends to infinity. For any cut after setting aside $s$ vertices, the number of backward arcs is at most $14(d+s)^2$ for maximum backward incidence $d$. Thus these examples are outside the earlier dispersed-cut numerical conditions. This comparison concerns the stated criteria.

### Why moving several letters helps

Close each directed path from $b$ to $a$ by the single missing step $a\to b$ opposite a backward crossing $b\to a$. The direct path is included and supplies one extra input, which makes the final comparison strict. A chain letter can repair the missing step. If removing that letter empties a required gap, a different step can become the only error. Counting the resulting inputs pays for this transfer.

For a long crossing, many chain letters may be available. Protect one occupant in each nonempty gap going from the left side of the cut to the right. Move a nonempty subset of the remaining eligible letters in their forced increasing order. Each letter is weighted by the reciprocal of an upper bound for its possible former locations, with an additional factor of one half. The geometric series over the number moved is bounded in the inverse count. In the forward count a telescoping product gives weight proportional to the span of the original arc.

## Finite controls

The [original 18-vertex](score-basin-W.txt) and [27-vertex](score-basin-harden-check.txt) prime obstructions were used in their saved orientations. Take the lexicographically first longest transitive chain and test cuts $(2j+1)/4$ with vertices on both sides. The table reports the tested minimum of $D(1+R+U)$, using the full original reversal tables.

| Order | $m$ | $k$ | $W$ | Cut | Tested minimum | Decreasing crossings | Sum of individual changes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 18 | 10 | 8 | $45/2$ | $7/4$ | $608/45$ | 6 of 6 | −347,293,410 |
| 27 | 14 | 13 | 37 | $35/4$ | $5472/289$ | 18 of 20 | −513,322,169,574,494 |

Neither cut meets the numerical hypothesis. The sums are for separate reversals in $T$. In particular the three root reversals remain increasing. See the [earlier all-length tests](basin-cuts.md) and the [test of every exterior split](unbounded-shores.md).

* [Transfer check](chain-transfer.py) · [Output](chain-transfer.txt). Tests all transitive triples of all 1,024 labelled order-five tournaments, including 28,560 augmented direct inputs. Also checks a four-pivot example where the error changes location, and the two prime obstructions.
* [Full-size inputs](chain-admissible.py) · [Output](chain-admissible.txt). Gives complete rules for large tournaments realizing both transfer cases under the stated cut condition. The test at $\ell=64M$ has 261,121 possible old assignments producing a single marked pattern. This uses over 99.6% of the inverse bound for that pattern.
* [Slot and prime checks](chain-slots.py) · [Output](chain-slots.txt). On 66 chain labels and six pivots, inclusion-exclusion and a separate calculation processing one chain label at a time reproduce 64,628,760,770,856,479,009,788,223 cycles. The transcript gives the exact new totals for the nine backward crossings tested. Each gives descent. Two smaller instances of the prime construction are checked by closing every pair under vertices that distinguish its members.

## Reproduction and verification scope

Use Python 3.12 or later and Tectonic, or add the option `--engine xelatex`. From this problem directory run

~~~sh
python3 -B dense-bundle.py --paper chain-packing
~~~

The [builder](dense-bundle.py) checks the bytes of every extracted member, compiles the extracted self-contained manuscript with no shell escape and rejects a final log with unresolved references, warnings or overflowing boxes. The supplied 12-page PDF was made with Tectonic 0.17 from the source archive and inspected visually on every page. No arXiv submission was made.

To replay the controls after extracting the bundle into a fresh directory, use Python 3.10 or later with assertions enabled.

~~~sh
cd anc
python3 -B chain-transfer.py > transfer.out
diff -u chain-transfer.txt transfer.out
python3 -B chain-admissible.py > admissible.out
diff -u chain-admissible.txt admissible.out
python3 -B chain-slots.py > slots.out
diff -u chain-slots.txt slots.out
~~~

[ChainPacking.lean](lean/dense/ChainPacking.lean) verifies five finite inequalities. They concern the sum of sorted spans, the subset product, the contribution of exceptional crossings, the two slot estimates combined, and the final numerical contradiction. The combinatorial maps and their multiplicities are written proofs. The [combined check](lean/dense/README.md) describes the formal proof of the path identity for the exact cycle convention and records the axioms used.

Independent readers checked the crossing argument and its transfers, the subset inverse, both lengths of slot, and the prime examples. Further tests included a nine-crossing order with a 76-digit legal count and 5,068 direct reversal comparisons in 2,150 smaller examples. The reviews clarified the order restriction, the tie and protection choices, adjacency in the full order and the source of the empty-gap argument. The strict interval cover also gives the endpoint $n=11k$.

## Scope and attribution

A large total radius can leave the bound above ineffective. A [subsequent argument with nested intervals](long-arcs.md) gives $m\le294912 k\sqrt{\log(\min(n,5k))}$ without a radius assumption. A tournament close to a linear order in number of arcs can still have no transitive part of comparable size. The [local boundary results](unbounded-shores.md) and this test constrain different cases. They leave the general question open.

The [Open Problem Garden formulation](https://www.openproblemgarden.org/op/adams_conjecture) and [public Lean problem](https://lefttosolve.com/p/opg-adams-conjecture) concern tournaments. [Thomassen’s disproof](https://doi.org/10.1016/j.jctb.2023.01.005) uses missing pairs. The one-letter and empty-gap comparisons developed here start from [Section 12 of the earlier paper](https://github.com/nazeeh111/open-mathematics/blob/cf9ad21cb17aa6307a1aaf6cd298fac2fbb2306a/problems/adams-tournaments/dense-cuts.pdf).

Nazeeh Abdul-Hadi selected the problem and prime case, specified the counting convention and required obstruction tests and independent verification. OpenAI Codex developed the proofs, implementation and manuscript. Independent Codex reviewers supplied an alternating-block construction and full-size tests that informed the examples and verification.
