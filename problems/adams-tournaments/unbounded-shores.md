# Reversing an arc near a dense subtournament with an unrestricted exterior

[Paper](unbounded-shores.pdf) · [LaTeX](unbounded-shores.tex) · [Source and tests](unbounded-shores-arxiv.tar.gz) · [Earlier paper](dense-cuts.md) · [Lean 4](lean/dense/README.md)

**Partial result, 12 December 2026.** The tournament question remains open. Reversing a single arc should strictly reduce the number of simple directed cycles in a nontransitive tournament. Count all lengths from three to the order, once up to rotation. We have no counterexample.

## What can happen in a counterexample?

Let $H$ be an induced subtournament on $h$ vertices. Suppose that every partition of $H$ into sets $U,V$ has at least $\delta |U||V|$ arcs in each direction for some fixed $\delta>0$. The entire tournament can be arbitrarily large relative to $H$, and may be prime. The constants and the minimum $h$ in the following results depend on the fixed parameters. The proofs do not supply numerical thresholds.

* **Excursions.** More than $ch$ directed paths must leave $H$ and return to it. Their nonempty interiors are pairwise disjoint and outside $H$. Starts are distinct, ends are distinct and each path has different ends. The [earlier square-root condition](dense-cuts.md) had the stronger conclusion that the decreasing reversal is inside $H$. The new linear condition allows a reversal anywhere.
* **Boundary.** At least $c' h^{3/2}$ arcs must enter $H$ and at least that many must leave. More generally, in any order of three parts $P,H,Y$ the sum of the numbers of arcs from $H$ to $P$, from $Y$ to $H$ and from $Y$ to $P$ must be at least $c'' h^{3/2}$. Theorem 7.1 also allows arbitrary exceptional vertices. If there are no exceptional vertices, the maximum degree in these backward arcs must be at least a fixed positive multiple of $h$.
* **Degrees.** With $q$ arcs leaving $H$, the sum of absolute deviations of the internal outdegrees from $(h-1)/2$ is $O_\delta(h+q)$. If every exterior vertex beats at least $\gamma h$ labels of $H$ for fixed $\gamma>0$, the maximum internal outdegree is at most $(h-1)/2+O_{\delta,\gamma}(1+q/h)$.
* **Regular parts.** If $H$ is regular and every exterior vertex beats at least $(1/2+\gamma)h$ labels of $H$ for fixed $0<\gamma<1/2$, there must be at least $c_\gamma h^2$ arcs leaving $H$. Theorem 1.3 gives a more general bound involving the exceptional exterior vertices and internal degree deficits.

Proposition 8.1 gives strong prime examples with $n=h^2+2h$, only $O(n)$ backward arcs in a suitable order, the full $h$ excursions and about $h^{7/4}/2$ outgoing boundary arcs. The quadratic condition proves descent for large members of this family. The global fixed-distance theorem alone does not reach it.

The outstanding case includes tournaments with few backward arcs relative to $n^2$ and no large induced part satisfying a fixed cut-density bound. A second difficulty occurs when exceptional boundary vertices allow enough visits to make the error in equation (20) comparable to its positive term.

## Why count runs?

A run is a maximal nonempty segment of a cycle in the specified exterior. Fix the words in the runs and their preceding vertices. To count legal completions, replace each predecessor row in the adjacency matrix by the row of the final letter of its word. There is no choice of first position on a cycle. A marked step counts one actual loss or one gain with exactly one wrong step.

Suppose no arc gives descent. A letter starting a run with an ordinary predecessor accounts for a loss on an arc going out of $H$. A gain on the same arc must have the letter at the end of a run. Lemma 4.1 bounds the number of ways to mark the return. Applying Cauchy–Schwarz twice gives a bound on the second moment of the run count without a factor for exterior size. The proof then changes the records to specify both ends. The second moment pays for atypically many runs and for the squared error of the remaining records. In Section 7, a direct transition from $Y$ to $P$ gives a separate mandatory node. Even a cycle missing $H$ can contribute a marked gain.

## Tests on the original tournaments

The [18-vertex](score-basin-W.txt) and [27-vertex](score-basin-harden-check.txt) tournaments are tested in the converse orientation, with the first $h$ labels as $H$. Reversing all arcs preserves each cycle count by reversing the cyclic order. In both tests $\delta=1/3$, $B$ is the three roots, $\gamma=1/10$, $X$ is empty, and the excursion number is exactly three. All excursions start at roots and the [transcript](shore-basins.txt) exhibits three of them.

| Order | $h$ | Total | Change at each root arc | Sum of separate changes over outgoing boundary arcs | Weighted sum in Section 6 |
|---:|---:|---:|---:|---:|---:|
| 18 | 6 | 188,912,652 | +5,213 | −231,425,562 | No arcs selected |
| 27 | 9 | 190,993,844,628,354 | +60,139,915 | −411,799,544,073,516 | −29,404,178,295,690 |

The boundary sums are computed by adding the changes for individual reversals. The weighted test at order 18 gives no conclusion. The [earlier certificate](basin-cuts.md) supplies six arcs in each example that decrease every length separately. The [increasing-quotient family](near-maximum.py) has one excursion for the indicated cyclic part. The tested arc still increases the total by 39 at order 12 and by 725 at order 16. The existence theorems do not select that arc.

## Reproduction and independent review

Build with Python 3.12 or later and Tectonic from this directory. Use the optional argument `--engine xelatex` for XeLaTeX.

~~~sh
python3 -B dense-bundle.py --paper unbounded-shores
tar -tzf unbounded-shores-arxiv.tar.gz
~~~

The [builder](dense-bundle.py) compiles the extracted source in a fresh directory. The supplied PDF used Tectonic 0.17 with a cached bundle. The final log passed the checks and every one of the 18 pages was inspected visually. The archive contains one top-level manuscript, compiler metadata, and the ancillary checks. No arXiv submission has been made.

Extract into an empty directory and run the following there, with Python 3.10 or later and assertions enabled.

~~~sh
cd anc
python3 -B shore-records.py > records.out
diff -u shore-records.txt records.out
python3 -B middle-records.py > middle.out
diff -u middle-records.txt middle.out
python3 -B shore-basins.py > basins.out
diff -u shore-basins.txt basins.out
~~~

* [First recording](shore-records.py) and [two-sided recording](middle-records.py) compare direct cyclic orders and single-wrong-step orders to independently reconstructed completions. They cover all 1,024 labeled order-five tournaments and fixed samples through order eight. The tests include contracted singletons and pairs, omitted labels, short expansions, frozen steps, and words missing the middle part. See the [first](shore-records.txt) and [second](middle-records.txt) transcripts. A small record can have gains and no true completions. The lower bound on true completions requires the asymptotic hypotheses.
* [Basin controls](shore-basins.py) count the original cycles by visits to the three roots, track exterior runs, check both totals and evaluate the signed tests using the saved reversal tables. The [output](shore-basins.txt) also checks finite instances of the prime construction by module closure.
* [RunMoment.lean](lean/dense/RunMoment.lean) proves the second-moment inequality and its first-moment consequence for finite sets, given explicit numerical bounds on starts and ends. The [combined replay](lean/dense/README.md) covers 23 declarations. No proof uses an admitted step or a new problem-specific axiom. The analytic estimates, the encoding of runs by matrix entries and the resulting asymptotic descent theorems are written proofs outside Lean.

Independent reviews checked the single-run and wholly exterior cases, the cyclic derivative with an arbitrary mandatory set, the frozen assignments, both moment estimates, the transfer to the weighted sign, and the prime construction. Fresh enumerations verified the marked orders and recovered the basin totals and changes. The reviews led to explicit restrictions in the abstract, a statement covering unfixed marks on exceptional columns, a clarification about one-node closing steps, and deterministic indexing in the basin test.

## Sources, status and contributions

The [earlier paper at its cited revision](https://github.com/nazeeh111/open-mathematics/blob/cf9ad21cb17aa6307a1aaf6cd298fac2fbb2306a/problems/adams-tournaments/dense-cuts.pdf) supplies the cyclic estimates, based on [Divoux and Wang](https://arxiv.org/abs/2610.23755). The [original tournament formulation](https://www.openproblemgarden.org/op/adams_conjecture) and the [public Lean target](https://lefttosolve.com/p/opg-adams-conjecture) were checked again on 12 December 2026. [Thomassen’s examples](https://doi.org/10.1016/j.jctb.2023.01.005) allow missing pairs. The [public degree-three proof](https://github.com/lefttosolve2/open-math-agents/pull/193039) and [arc-connectivity-three proof](https://github.com/lefttosolve2/open-math-agents/pull/257394) by @zaileron settle subsidiary cases. The [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/196615) still leaves the case of every nontrivial directed cut having at least four arcs each way. We found no proof of the full statement or prior proof of the local estimates here. This search does not establish priority.

Nazeeh Abdul-Hadi selected the problem and the focus on prime tournaments, required tests on the saved obstructions, and set the counting and verification criteria. OpenAI Codex developed the proofs, implementations and manuscript. Independent Codex reviewers audited the arguments and finite tests.
