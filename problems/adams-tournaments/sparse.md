# Sparse intervals in the score order

[Paper](sparse.pdf) · [LaTeX](sparse.tex) · [Source and checks](sparse-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Sources and contributions](reversal-status.md)

**Partial result, 16 December 2026.** Count all simple directed cycles once up to rotation. Order the vertices of a strong tournament by nondecreasing outdegree with ties broken arbitrarily. Call an arc to a higher rank a rise. Let $G$ be the maximum rank difference on a rise. For each fixed $0<\delta<1$, a strong counterexample with sufficiently large $G$ must have **more than $G^{2-\delta}$ rises** among the ranks within $100G$ of the tail of every longest rise. This uses no restriction on modules, order divided by $G$, or the maximum number of incidences at one vertex.

Theorem 1.1 is local. Start at rank $a$ with a rise of length at least $\alpha g$ for fixed $0<\alpha\le1$. Only rises meeting the ranks within $40g$ of $a$ need span at most $g$. Under the same sparsity condition at this scale the decreasing arc can be chosen within $12g$ of $a$. It has a positive difference of interval scores at least $c_{\alpha,\delta}g$ on some subinterval within $10g$. A score on an interval counts wins there with half a point for one's own label, if present. The difference is the head score minus the tail score.

## What this reduces

Let $m$ be the least over vertex orders of the maximum number of disjoint rises at any one prefix cut. For every fixed $\epsilon>0$, a strong counterexample has

$$G=O_\epsilon(m^{1+\epsilon}),\qquad
\operatorname{cw}(T)=O_\epsilon(m^{2+\epsilon}),\qquad
G=O_\epsilon(\operatorname{cw}(T)^{1/2+\epsilon}).$$

The first two estimates also hold with directed pathwidth in place of $m$. The vertices within $102G$ of the tail of a longest rise require at least $G^{2-\epsilon}$ reversals to become transitive for large $G$. These are asymptotic bounds. There is no asserted numerical threshold.

For any specified $k$-set $S$ let $d$ be the minimum possible maximum rise length after deleting $S$. If $G>K_\epsilon(1+d+k)^{1+\epsilon}$, some decreasing arc touches $S$. On the infinite prime family of Proposition 9.1 this forces at least 22 decreasing arcs incident with a specified vertex. The family remains strong after any three deletions and has linearly many disjoint triangles. In every order the interval length in the [earlier span theorem](span.md) is at most five times its local incidence parameter plus 40.

A potential counterexample may have bounded $G$, or have a concentration of rises near each longest rise whose density exceeds every fixed negative power of $G$ for large $G$. The earlier [global density theorem](dense-cuts.md) still requires subquadratic distance from transitivity when the order grows.

## Labelled tests

[All records](sparse-basins.txt) · [Calculation](sparse-basins.py) · [Original obstructions](basin-cuts.md)

| Order | Total cycles | Decreasing arcs | $G$ | Rises | Cutwidth | $m$ | Largest failing doubled interval score |
|---:|---:|---:|---:|---:|---:|---:|---:|
|18|188912652|39|10|36|13|4|8|
|27|190993844628354|84|16|61|21|4|15|

The rise and span columns break ties by increasing label. The last column takes the maximum over all tie orders. In each example 18 fixed arcs stay strictly above that bound in every tie order. All three root reversals increase the total. The upper bound $m\le4$ uses a matching and an equal-size vertex cover at each cut. The lower bound enumerates every cover of size three and all allowed nested prefixes. The search fails to reach prefix sizes seven and four respectively.

Even a unique maximizer of the interval difference can fail. The same file gives the complete outgoing masks and all 83 reversal totals for two prime examples. Reversal at the unique maximizer raises $395$ to $399$ at order eight and $21427$ to $21446$ at order eleven. In the latter it is a rise between vertices of equal score. Both examples have decreasing arcs elsewhere.

## Replay and verification

Extract the archive and follow `anc/README.txt`. To run the Python checks from this folder use Python 3.10 or newer with assertions enabled.

```sh
for t in sparse-maps sparse-prime sparse-basins; do
    python3 -B "$t.py" > "$t.out" || exit 1
    diff -u "$t.txt" "$t.out" || exit 1
done
```

* [Local word tests](sparse-maps.py) check [1,316 labelled path reconnections](sparse-maps.txt), all 16 status patterns, 5,160 orders in the seven-band case, 4,634 split and rejoin operations and 384 inversions of the record deletion. The last tests include runs extending beyond the local range, with both true and formal marks.
* [Prime family checks](sparse-prime.py) build examples through order 133 and test all pair closures, shortcuts and symmetries. The [interval regression](sparse-prime.txt) includes 6,210 intervals in six orders. When the specified vertex is outside the interval only a one-sided rank estimate is available.
* [Sparse.lean](lean/dense/Sparse.lean) checks the row-drop count for swaps, the eleven permutations of contracted pieces and their link types, the order disjunction, and iteration at arbitrary integer depth. It applies the [path-to-cycle theorem](lean/dense/PathBridge.lean) to the original cycle definition given explicit inequalities on the marked path counts. The general constructions yielding these estimates, the asymptotic estimates, the width consequences and the examples are written proofs. No unproved inequality is declared as a Lean axiom.
* Separate Codex review sessions using fresh contexts checked the proof and the final local statement. One found an overstrong intermediate two-sided inequality for the prime example. The corrected calculation uses each side only when the corresponding tail of the interval is nonempty. A separate count from the four masks matched every reversal total, using disjoint paths across the ordered blocks for the larger two examples. These are internal checks. External peer review is outstanding.

The [build script](reversal-bundle.py) assembles one top-level article with ancillary data, checks extracted bytes and runs pdfLaTeX three times in that directory. Use Python 3.12 or newer with `python3 -B reversal-bundle.py sparse --work /tmp/adams-build`. The PDF was compiled from the supplied archive and all 19 pages were visually checked. No arXiv submission has been made.
