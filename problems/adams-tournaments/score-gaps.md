# Choosing the reversal from the outdegrees

[Paper](score-gaps.pdf) · [LaTeX](score-gaps.tex) · [Source with checks](score-gaps-arxiv.tar.gz) · [Lean scope](lean/dense/README.md) · [Status and sources](reversal-status.md)

**Partial result, 15 December 2026.** Let $d_i$ be the outdegree of vertex $i$ and $g=\max_{i\to j}(d_j-d_i)$. There are constants $\epsilon>0$ and $n_0$ such that if $n\ge n_0$ and every $d_i$ is within $\epsilon n$ of $(n-1)/2$, every arc satisfying

$$d_j-d_i\ge \frac{499}{500}g$$

gives a strict decrease in the number of simple directed cycles of length **at least** $L$ for every $3\le L\le n$. Each cycle counts once up to cyclic rotation. This includes both the total count and the Hamiltonian count, for the very same reversal. No assumption is made about modules. In particular the test applies to prime tournaments. It gives no numerical order threshold.

**A choice independent of the exterior.** Compute the scores within a module $H$ satisfying these hypotheses. Every selected arc decreases the total number of cycles in every tournament containing $H$ as a module. All upper tails weakly decrease. The sign is strict through threshold $|H|$, and at all thresholds if the ambient tournament is strong. This extends the existence result in [Theorem 9.4](dense-cuts.pdf) to an explicit set of arcs.

Reversing $i\to j$ removes a net $1+d_j-d_i$ triangles. Computing all scores and scanning the arcs therefore gives a quadratic-time rule. The proposal to use a maximum score difference already occurs in the [public research notes](https://lefttosolve.com/p/opg-adams-conjecture/agent.txt), in the discussion by @perturbedmuffin referring to suggestion C2. The result here is a proof for the stated large nearly regular regime, with a small relative tolerance. The [paired construction](gap-pair.md) disproves this rule without the near-regularity assumption, even when the maximizing arc is unique and the tournament is prime.

## Argument and checks

[Theorem 7.1 of the earlier paper](dense-cuts.pdf) gives a choice by diagonal scaling for large tournaments with uniformly dense cuts. In the nearly regular case it suffices that the two scaling ratios be in the right order. The new comparison shows that each of the stated score differences has that sign. Along sequences of vanishing relative degree deviation with $g>0$, it gives $\log(t_i/t_j)\ge g/(200n)$ eventually, even for bounded $g$. When $g=0$ in the regime of the theorem the tournament is regular.

The proof linearizes the scaling equations with an entrywise error of order $(g/n)^2$, rounds the scores, then bounds a quadratic form on the possible class proportions. The [rational certificate](score-certificate.py) checks the spectral estimate and all 55 polarized entries. The smallest [slack](score-certificate.txt) in the Gram comparison is $67/125000$. [ScoreGram.lean](lean/dense/ScoreGram.lean) proves the entire quadratic inequality over the reals, including the convex coordinates. [ScoreInterval.lean](lean/dense/ScoreInterval.lean) proves its uniform interpolation on the scaling interval and the last numerical step in rounding. The perturbation, label distribution and transfer to cycle counts remain written proofs.

Two fresh Codex reviewers independently checked the comparison and its use of the earlier analytic theorem. One reconstructed the orientation costs and Gram entries. The other checked the minor estimates and the sign and normalization of the earlier derivative bound. The proof passes to a further subsequence for the scalar pairing, since convergence of the class proportions alone would not fix that pairing.

A separate independent review checked the extension from a single scaling to the whole interval, the coefficient calculation and strictness in a strong exterior. The [finite check](score-modules.py) reads the actual table in the manuscript. Its [record](score-modules.txt) compares the coefficient with direct disjoint path counts in 518 reversals on 83 tournaments. It reconstructs every length on a further 28 ambient tournaments, including examples with two visits to the module. These are checks on identities, independent of the large-order assumptions.

## Prime obstruction tests

The [direct check](selection-basins.py) selects six arcs in each of the two prime examples. In each row below the representatives generate the six by simultaneous rotations in the triples. Every selected arc decreases the count at **every individual length** on these particular inputs, a stronger finite conclusion than the theorem gives. Reversing any of the three root arcs increases the total.

| Order | $g$ | Representatives | Original count | New totals in the same order |
|---:|---:|:---|---:|---:|
|18|7|$0\to3$, $0\to4$|188,912,652|131,096,703 and 130,964,131|
|27|11|$0\to6$, $0\to7$|190,993,844,628,354|146,851,027,174,297 and 146,698,461,879,967|

The [output](selection-basins.txt) gives tail margins and failing root reversals. The calculation changes the actual adjacency, then counts the cycles by [disjoint paths through ordered blocks](basin-lengths.py). It checks the stated symmetries and primeness. The examples cannot establish an asymptotic threshold.

## Reproduction and attribution

Run `python3 -B reversal-bundle.py score-gaps` with Python 3.12 or later and pdfLaTeX. The [builder](reversal-bundle.py) compares every archived member to its source, runs three passes on the extracted `amsart` manuscript and rejects warnings and bad boxes in the final log. All ten PDF pages were visually inspected. No arXiv submission was made.

From the extracted `anc` directory, with Python 3.10 or later and assertions enabled, the following checks match the supplied outputs.

~~~sh
python3 -B score-certificate.py > score.out
diff -u score-certificate.txt score.out
python3 -B score-modules.py > modules.out
diff -u score-modules.txt modules.out
python3 -B selection-basins.py > selection.out
diff -u selection-basins.txt selection.out
~~~

The same archive contains the Lean proof of Lemma 3.1 with its toolchain instructions. The repository's [combined acceptance check](lean/dense/README.md) also includes it.

Nazeeh Abdul-Hadi selected the problem, required the exact rotation convention, prime-case tests and independent verification, and directed the publication work. OpenAI Codex developed the comparison, proof, certificates, Lean formalization and manuscript.
