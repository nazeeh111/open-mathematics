# Reversing an arc near a dense subtournament with an unrestricted exterior

[Paper](unbounded-shores.pdf) · [LaTeX](unbounded-shores.tex) · [Source and tests](unbounded-shores-arxiv.tar.gz) · [Earlier paper](dense-cuts.md) · [Lean 4](lean/dense/README.md)

**Partial result, 12 December 2026.** The tournament question remains open. Reversing a single arc should strictly reduce the number of simple directed cycles in a nontransitive tournament. Count all lengths from three to the order, once up to rotation. We have no counterexample.

## A part far from transitive

Let $D$ be an induced part of order $h$ in an $n$-vertex tournament. Write $b(D)$ for the fewest backward arcs in a linear order of $D$. This equals the fewest reversals that make $D$ transitive. Fix $a>0$ and suppose $b(D)\ge a h^2$. We allow the exterior to have any size. The results apply to prime tournaments and require no uniformity of the internal cuts of $D$.

In a counterexample, for sufficiently large $h$ depending on $a$, all of the following are necessary.

* **Short returns (Theorem 9.1).** At least $c h$ pairwise vertex-disjoint directed paths of length two or three have distinct ends in $D$ and all internal vertices outside $D$. Even the endpoints are disjoint across paths.
* **Boundary (Corollary 12.2 and Theorem 13.2).** For **every** partition of the exterior into $P,Y$, the three-part order $P,D,Y$ has
  $$q=e(D,P)+e(Y,D)+e(Y,P)\ \ge\ \max\{c_a h^{3/2},\ h^2\exp(-C_a n/h)\}.$$
  Here $e(U,V)$ counts arcs from $U$ to $V$. Some vertex is incident to at least $c_a h$ of these $q$ arcs. Taking either outer part empty gives the same bounds separately in each direction across the boundary of $D$. For $q\le h^{2-\epsilon}$, the order $n$ must be at least $(\epsilon/C_a)h\log h$.
* **Exceptional vertices (Theorem 12.1).** Set aside any $r$ vertices outside $P,D,Y$ before counting the backward arcs. If their maximum incidence is at most $\eta h$ and $r(r+q/h)\le c h$, there is descent in the original tournament. This is a sufficient test, with constants depending only on $a$.
* **Small cuts (Corollaries 9.2 and 12.3).** For fixed $C>0$, every sufficiently large set of size $h\le C d$, where $d$ is the minimum semidegree, must have at least $c_C h^{3/2}$ boundary arcs each way. If $d$ tends to infinity, the first and last strong components after deleting any $o(d)$ vertices must each have order growing faster than $d$.

These are necessary conditions for a counterexample. The constants and order thresholds are existential. The bounds do not select a backward arc in an arbitrary three-part order. The exact obstruction below shows why that distinction matters.

## Additional bounds for a part with dense cuts

Let $H$ be an induced subtournament on $h$ vertices. Suppose that every partition of $H$ into sets $U,V$ has at least $\delta |U||V|$ arcs in each direction for some fixed $\delta>0$. The entire tournament can be arbitrarily large relative to $H$, and may be prime. The constants and the minimum $h$ in the following results depend on the fixed parameters. The proofs do not supply numerical thresholds.

* **Excursions.** More than $ch$ directed paths must leave $H$ and return to it. Their nonempty interiors are pairwise disjoint and outside $H$. Starts are distinct, ends are distinct and each path has different ends. The [earlier square-root condition](dense-cuts.md) had the stronger conclusion that the decreasing reversal is inside $H$. The new linear condition allows a reversal anywhere.
* **Boundary.** At least $c' h^{3/2}$ arcs must enter $H$ and at least that many must leave. More generally, in any order of three parts $P,H,Y$ the sum of the numbers of arcs from $H$ to $P$, from $Y$ to $H$ and from $Y$ to $P$ must be at least $c'' h^{3/2}$. Theorem 7.1 also allows arbitrary exceptional vertices. If there are no exceptional vertices, the maximum degree in these backward arcs must be at least a fixed positive multiple of $h$.
* **Degrees.** With $q$ arcs leaving $H$, the sum of absolute deviations of the internal outdegrees from $(h-1)/2$ is $O_\delta(h+q)$. If every exterior vertex beats at least $\gamma h$ labels of $H$ for fixed $\gamma>0$, the maximum internal outdegree is at most $(h-1)/2+O_{\delta,\gamma}(1+q/h)$.
* **Regular parts.** If $H$ is regular and every exterior vertex beats at least $(1/2+\gamma)h$ labels of $H$ for fixed $0<\gamma<1/2$, there must be at least $c_\gamma h^2$ arcs leaving $H$. Theorem 1.3 gives a more general bound involving the exceptional exterior vertices and internal degree deficits.

Proposition 8.1 gives strong prime examples with $n=h^2+2h$, only $O(n)$ backward arcs in a suitable order, the full $h$ excursions and about $h^{7/4}/2$ outgoing boundary arcs. The quadratic condition proves descent for large members of this family. The global fixed-distance theorem alone does not reach it.

The unresolved regime includes growing strong tournaments with $b(T)=o(n^2)$, where every normalized incoming prefix count in indegree order can tend to zero. At smaller scales the required boundary arcs can still concentrate on a few vertices. Equation (20) leaves a quadratic error in the number of visits. The proof needs to control that error or find a different decreasing reversal.

## Why count runs?

A run is a maximal nonempty segment of a cycle in the specified exterior. Fix the words in the runs and their preceding vertices. To count legal completions, replace each predecessor row in the adjacency matrix by the row of the final letter of its word. There is no choice of first position on a cycle. A marked step counts one actual loss or one gain with exactly one wrong step.

Suppose no arc gives descent. A letter starting a run with an ordinary predecessor accounts for a loss on an arc going out of $H$. A gain on the same arc must have the letter at the end of a run. Lemma 4.1 bounds the number of ways to mark the return. Applying Cauchy–Schwarz twice gives a bound on the second moment of the run count without a factor for exterior size. The proof then changes the records to specify both ends. The second moment pays for atypically many runs and for the squared error of the remaining records. In Section 7, a direct transition from $Y$ to $P$ gives a separate mandatory node. Even a cycle missing $H$ can contribute a marked gain.

For the more general results, first order $D$ by increasing indegree. A positive interval of the limiting normalized incoming cut count gives a large part with dense cuts on linear scales. Section 11 forces its degrees to be nearly equal in total absolute deviation under the no-descent assumption and a sparse outer boundary. Discarding a small exceptional set leaves a part with uniform cut density.

Two different records are used in the proof of Theorem 12.1. The first supports a change of successors at a bounded number of places, keeping one cyclic order, when many visits use distant letters. The second makes it possible to insert a prescribed local backward arc and recover its old placement by choosing at most two word ends. Proposition 13.1 bounds the number of newly exposed local backward arcs by a constant times the original count. In Theorem 13.2 the cost of recovering the letters is exponential in $n$, whereas displacing a positive fraction of the words saves a factor exponential in $h\log(h^2/q)$.

## Tests on the original tournaments

The [18-vertex](score-basin-W.txt) and [27-vertex](score-basin-harden-check.txt) tournaments are tested in the converse orientation, with the first $h$ labels as $H$. Reversing all arcs preserves each cycle count by reversing the cyclic order. In both tests $\delta=1/3$, $B$ is the three roots, $\gamma=1/10$, $X$ is empty, and the excursion number is exactly three. All excursions start at roots and the [transcript](shore-basins.txt) exhibits three of them.

| Order | $h$ | Total | Change at each root arc | Sum of separate changes over outgoing boundary arcs | Weighted sum in Section 6 |
|---:|---:|---:|---:|---:|---:|
| 18 | 6 | 188,912,652 | +5,213 | −231,425,562 | No arcs selected |
| 27 | 9 | 190,993,844,628,354 | +60,139,915 | −411,799,544,073,516 | −29,404,178,295,690 |

The boundary sums are computed by adding the changes for individual reversals. The weighted test at order 18 gives no conclusion. The [earlier certificate](basin-cuts.md) supplies six arcs in each example that decrease every length separately. The [increasing-quotient family](near-maximum.py) has one excursion for the indicated cyclic part. The tested arc still increases the total by 39 at order 12 and by 725 at order 16. The existence theorems do not select that arc.

### Every split of the exterior

Use the saved orientations and let $D$ consist of labels $0,\ldots,h-1$. The [short paths](short-returns.txt) include three completely disjoint returns of length two in each case. Every return ends at one of the three roots, so three is the maximum. The [split check](middle-checks.txt) tests every choice of $P$ and $Y$. The two minima in the table are taken separately. Each sum is over the original single-arc changes on the three classes of backward arcs.

| Order | $h$ | $b(D)$ | Splits | Minimum $q$ | Minimum maximum incidence | Nonnegative sums |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 6 | 4 | 4,096 | 24 | 6 | 4,064 |
| 27 | 9 | 10 | 262,144 | 36 | 9 | 262,137 |

For each tournament **exactly one split has no decreasing backward arc**. At order 18, take $P=\{12,\ldots,17\}$. All 72 backward reversals increase the total by at least 3,232,473 each. At order 27, take $P=\{15,\ldots,26\}$. All 168 increase it by at least 2,039,993,258,059 each. A decreasing arc into $D$ forces its exterior tail into $P$ to avoid a decreasing backward arc. A decreasing arc out of $D$ similarly forces its exterior head into $Y$. These constraints alone fix all exterior labels in both examples. The six previously certified arcs remain decreasing elsewhere.

## Reproduction and independent review

Build with Python 3.12 or later and Tectonic from this directory. Use the optional argument `--engine xelatex` for XeLaTeX.

~~~sh
python3 -B dense-bundle.py --paper unbounded-shores
tar -tzf unbounded-shores-arxiv.tar.gz
~~~

The [builder](dense-bundle.py) compiles the extracted source in a fresh directory. The revised archive at [5494c62](https://github.com/nazeeh111/open-mathematics/commit/5494c62874a2688121f8e3ae85b5cb670c40dfe9) rebuilt with Tectonic 0.17 and a cached bundle. The final log passed the checks and all 36 pages of the published PDF were inspected visually. The local rebuild had some different line and page breaks. The archive contains one top-level manuscript, compiler metadata, and the ancillary checks. No arXiv submission has been made.

Extract into an empty directory and run the following there, with Python 3.10 or later and assertions enabled.

~~~sh
cd anc
python3 -B shore-records.py > records.out
diff -u shore-records.txt records.out
python3 -B middle-records.py > middle.out
diff -u middle-records.txt middle.out
python3 -B short-returns.py > returns.out
diff -u short-returns.txt returns.out
python3 -B middle-checks.py > checks.out
diff -u middle-checks.txt checks.out
python3 -B shore-basins.py > basins.out
diff -u shore-basins.txt basins.out
~~~

* [First recording](shore-records.py) and [two-sided recording](middle-records.py) compare direct cyclic orders and single-wrong-step orders to independently reconstructed completions. They cover all 1,024 labeled order-five tournaments and fixed samples through order eight. The tests include contracted singletons and pairs, omitted labels, short expansions, frozen steps, and words missing the middle part. See the [first](shore-records.txt) and [second](middle-records.txt) transcripts. A small record can have gains and no true completions. The lower bound on true completions requires the asymptotic hypotheses.
* [Basin controls](shore-basins.py) count the original cycles by visits to the three roots, track exterior runs, check both totals and evaluate the signed tests using the saved reversal tables. The [output](shore-basins.txt) also checks finite instances of the prime construction by module closure.
* [Short-return checks](short-returns.py) test ordered separation on all 1,096 labelled tournaments of orders three through five. They also check the bound on distant words when at least two middle labels survive. The [repair and insertion tests](middle-checks.py) enumerate 351,504 block matchings and check all 53,112 three-row corrections of the 17,704 tours retaining a wrong step. They check inversion of local insertions on all order-five tournaments and selected records in both prime examples. These calculations are finite controls for the combinatorics.
* [RunMoment.lean](lean/dense/RunMoment.lean) proves the second-moment inequality and its first-moment consequence for finite sets given explicit numerical bounds on starts and ends. [ShortReturns.lean](lean/dense/ShortReturns.lean) proves the ordered separation after blocking every short return, the union size bound and the two-incidences-per-letter counting implication. The [combined replay](lean/dense/README.md) covers 40 declarations, including five in the [transitive chain paper](chain-packing.md) and nine in the [long arc paper](long-arcs.md). No proof uses an admitted step or a new problem-specific axiom. The analytic estimates, the encoding of runs by matrix entries and the resulting asymptotic descent theorems are written proofs outside Lean.

Independent reviews checked the single-run and wholly exterior cases, the cyclic derivative with an arbitrary mandatory set, the frozen assignments, both moment estimates, the transfer to the weighted sign, and the prime construction. Fresh enumerations verified the marked orders and recovered the basin totals and changes. The reviews led to explicit restrictions in the abstract, a statement covering unfixed marks on exceptional columns, a clarification about one-node closing steps, and deterministic indexing in the basin test.

Further independent readers checked the passage from a maximal packing to short returns, insertion while retaining distant words, the change of successors preserving one cycle, the irregular middle part, the two counting arguments of Section 12, and the dependence on exterior size. The reviews led to the explicit restriction $0<\lambda<1/4$ in the many-run comparison, the choice of the common derivative direction before fixing the deletion budget, and the distinction between the optional upper bound and the full-node lower bound. A separate check of all 32,768 labelled order-six tournaments verified the visit charges for four exceptional sets. The review of the asymptotic extensions assumes the earlier cyclic and matrix estimates under their stated hypotheses.

## Sources, status and contributions

The [earlier paper at its cited revision](https://github.com/nazeeh111/open-mathematics/blob/cf9ad21cb17aa6307a1aaf6cd298fac2fbb2306a/problems/adams-tournaments/dense-cuts.pdf) supplies the cyclic estimates, based on [Divoux and Wang](https://arxiv.org/abs/2610.23755). The [original tournament formulation](https://www.openproblemgarden.org/op/adams_conjecture) and the [public Lean target](https://lefttosolve.com/p/opg-adams-conjecture) were checked again on 12 December 2026. [Thomassen’s examples](https://doi.org/10.1016/j.jctb.2023.01.005) allow missing pairs. The [public degree-three proof](https://github.com/lefttosolve2/open-math-agents/pull/193039) and [arc-connectivity-three proof](https://github.com/lefttosolve2/open-math-agents/pull/257394) by @zaileron settle subsidiary cases. The [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/196615) still leaves the case of every nontrivial directed cut having at least four arcs each way. We found no proof of the full statement or prior proof of the local estimates here. This search does not establish priority.

Nazeeh Abdul-Hadi selected the problem and the focus on prime tournaments, required tests on the saved obstructions, and set the counting and verification criteria. OpenAI Codex developed the proofs, implementations and manuscript. Independent Codex reviewers audited the arguments and finite tests.
