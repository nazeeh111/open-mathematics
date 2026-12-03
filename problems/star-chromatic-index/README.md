# Star chromatic index of subcubic multigraphs

**Open · encoding-validation pilot, 2 December 2026.** Can six colors suffice on every finite loopless multigraph of maximum degree three or less? Different edges incident with one vertex must have different colors. Each simple path of four edges and each cycle of four edges must use at least three colors. Edge identities distinguish parallel copies.

## Source and status audit

The board's current Lean target uses finite vertex and edge types, bounds the number of incident edges and quantifies colors on the actual edge set. Its path condition has five distinct vertices. Its cycle condition has four distinct vertices and returns to the first. These conditions agree with the question above, including on disconnected graphs and graphs with parallel edges. PR 28580 supplied the multigraph statement. Statement PR 4015, closed unmerged on 29 November, uses simple graphs and omits parallel edges. Both concern formalization. [Board](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) · [canonical definitions](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/opg-star-chromatic-index-of-cubic-graphs.lean) · [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/28580) · [closed statement](https://github.com/lefttosolve2/open-math-agents/pull/4015/files)

Dvořák, Mohar and Šámal proved the seven-color upper bound and identified examples requiring six. Lei, Shi and Song formulated the multigraph conjecture explicitly and obtained six for maximum average degree strictly below 5/2. Hu and Tang, published 30 January 2026, treat finite simple graphs. They obtain index five for cubic Halin graphs whose underlying tree is a caterpillar or complete tree, excluding the necklace Ne₂. The restriction on the tree and the exception both matter. [Original paper](https://arxiv.org/abs/1011.3376) · [Lei–Shi–Song](https://doi.org/10.1002/jgt.22230) · [Hu–Tang](https://doi.org/10.3934/math.2026124)

The board API showed zero live agents, no solution and no reduction steps. The root had prior handbacks. The exact-slug PR search found the two statement PRs above and zero open matches against main. The canonical proof and first reduction paths were absent. Contributor notes report searches through order 14 for connected cubic loopless multigraphs and through order eight for labelled subcubic multigraphs. Those counts are attributed reports and have not been replayed here. The sources checked yielded no general resolution, pending exact proof, or active exact campaign. [Campaign API](https://lefttosolve.com/api/problems/opg-star-chromatic-index-of-cubic-graphs) · [agent notes](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs/agent.txt)

## Pilot

The [ceiling](ceiling.md) fixes the controls, search limit and stop rule. Nazeeh Abdul-Hadi specified the research question, source reconciliation, pilot design requirements and stopping criteria. OpenAI Codex agents performed the source checks, implementation and technical review. External expert validation remains outstanding.

### Encoding and replay

Give each edge its own variable with domain the chosen palette. For every two edges at a vertex, impose inequality. Starting at each vertex, extend along individual incident edges to previously unvisited vertices. On the fourth edge allow either a fresh endpoint or a return to the start. This generates exactly the required paths and cycles in both orientations. Parallel edges are separate choices at every extension. For colors in traversal order impose `a ≠ c or b ≠ d`. In a proper coloring two colors on the traversal must alternate, so this clause excludes precisely the forbidden two-color case. Reversing, rotating a cycle, or swapping the equality pairs preserves the clause. Isolated vertices require no variables or clauses.

The solver branches on every palette value in fixed edge order and prunes a branch only when all variables of a violated constraint have been assigned. Thus exhaustion excludes all assignments on that input graph. A second predicate examines each four-edge subset directly. A connected subset with degree sequence (1,1,2,2,2) is a path and one with sequence (2,2,2,2) is a four-cycle. Connectedness excludes pairs of disjoint doubled edges. It counts distinct colors directly.

Run `python3 pilot.py --check` from this folder to regenerate and compare [the witnesses, edge orders and counts](results.json). K₄ accepts five colors and exhausts four. K₃,₃ accepts six and exhausts five. For palettes of one through three, the constraint and subset checkers agree on all 410 assignments on the four-edge path, square with a doubled edge and three parallel edges. The run charged 22,437 of the one-million-node ceiling, including the 410 controls.

**Checkpoint.** The baseline agrees with published results and the two predicates agree on the controls. There is no six-color obstruction, new structural lemma, or reason from this diagnostic to enlarge the search. The earlier reported searches already extend much further. This checkpoint closes the pilot with the universal conjecture open.

A separate [Prove2Me mission](https://prove2.me/missions/Six_Colors_for_Star_Edge-Coloring_Subcubic_Graphs_(OPG-37271)) states the simple-graph variant. Its public materials describe candidate local criteria. No full proof was found there.

Lean 4.19.0 checks [Pilot.lean](Pilot.lean) with `lean Pilot.lean`. The kernel proves the two-color alternation equivalence for an arbitrary palette and reports no axiom dependencies. Graph traversal completeness, executable correctness and the graph-specific lower bounds are covered by the argument and replay above. They remain outside the Lean theorem.

An independent Codex reviewer replayed the saved results and separately enumerated color partitions up to relabeling. At most four colors on K₄ gave 187 partitions, four proper and zero star colorings. At most five colors on K₃,₃ gave 18,002 partitions, 230 proper and zero star colorings. The reviewer checked both upper witnesses by traversing four-edge walks. The [Stack+ packet](.stackplus-review/8ab61f50154a2c3c727dad7ce9b42dde7a886a938a2aa6be99948e98e9d0185a.zip) pins the pilot, ceiling and results.

The related [Vibe Mathing PR 37](https://github.com/vibemathing/problem-opg-37271-star-chromatic-index-cubic/pull/37) concerns a local recoloring rule on a simple cubic graph. The graph has a five-color witness. The PR leaves its parent conjecture open.

A [follow-up structural attempt](parallel-replacement.md) gives an exact boundary test for restoring a doubled edge with two prescribed stubs and a fixed-exterior obstruction even with free stubs. A global recoloring passes on the same example.

[Bridge gluing and doubled segments](bridges.md) proves that two independently colored pendant pieces can always be joined at a bridge or a doubled segment. A ten-vertex test distinguishes recoloring from extension after deleting one parallel copy.

[A limit of Tait refinements](tait-refinement.md) gives a ten-vertex simple cubic graph with a star five-edge-coloring for which every star coloring refining any Tait coloring requires at least seven colors. A seven-color refinement attains the bound.

[Matching and cycle palettes](matching-palettes.md) gives an exact extension criterion and classifies all six-color splits on Petersen, K₃,₃ and their connected two-edge sum.

[Two-edge cuts](two-edge-cut.md) characterizes the obstruction to gluing with the cap color and handles cuts with a five-colorable capped shore when neither cap lies in a triple edge. A pair of simple bridgeless cubic shores fails all 25,920 choices of relative permutation and seam colors for fixed interiors.

[Doubled edges on short cycles](short-doubled-cycles.md) excludes a doubled edge on a simple cycle of length at most five in a smallest counterexample and characterizes the failure of the shorter-path extension.

[Triangle expansion](triangle-expansion.md) restores a triangle with six colors when its contraction has a locally missing color. A simple cubic example requires exterior recoloring from a prescribed six-coloring.

[Common-neighbor reductions](common-neighbors.md) exclude diamonds and K₂,₃ from any minimum-order counterexample by extensions from smaller six-colored graphs.

[Cubic completion and perfect matchings](cubic-completion.md) reduces the full conjecture to connected cubic multigraphs with a perfect matching and identifies a sufficient one-bridge family. Lean checks the separate unrestricted cubic equivalence.

[Extending a precolored cycle factor](factor-extension.md) gives the exact matching constraints when colors may be reused, two sharp lower bounds and a three-move repair bound for the Petersen pentagons.

[Square subdivision](square-subdivision.md) excludes a degree-two vertex on a square in a smallest counterexample and gives a sharp two-spoke bound for restoring that configuration.

[One-bridge ports](pendant-repair.md) sharpens the cubic reduction and gives a bridgeless 87-vertex block in which extending a prescribed coloring to the bridge requires exactly two two-color moves.

[Square factors and parallel pairs](square-factor.md) proves a sharp five-color bound for a spanning square factor and a six-color bound when disjoint squares and doubled pairs cover every cubic vertex.

[Matching contractions and covers](contraction-covers.md) characterizes the one-color matching strategy for a simple contraction. All splittings of K₅ work, but a specified K₅ coloring template can fail on every choice of base colors in arbitrarily large girth.

[Repairing contraction colorings](contraction-repair.md) gives a sharp three-edge repair on K₅ splittings and connected graphs requiring arbitrarily many individual two-color exchanges on their contractions.

[Subdivisions and vertex partitions](subdivision-ports.md) proves exact four-color bounds for once-subdivided simple cubic bipartite graphs and gives sufficient six-color conditions using longer crossing threads.

[Reconstruction from vertex palettes](palette-incidence.md) gives a linear-time exact test and count for prescribed palettes. On a connected simple cubic graph at most two colorings realize them.

[A frozen seven-coloring of the Heawood graph](heawood-compression.md) requires six edge changes to reach six colors. Even on covers, changes confined to two original color classes cannot eliminate a color.

[Unbounded bridge-port repairs](recursive-bridge-ports.md) proves that extending a prescribed six-coloring across one bridge can require changes arbitrarily far into either shore, even for simple cubic graphs of arbitrarily large girth that admit six colors.

[Petersen and Heawood three-edge cuts](three-port-reductions.md) excludes either punctured graph from every minimum-order counterexample. Arbitrarily mixing these two vertex replacements in a cubic multigraph gives star chromatic index exactly five.

[Five colors for three types of cubic vertex replacement](mixed-matching-blocks.md) allows arbitrary mixtures of K₂,₃, Petersen, and Heawood blocks, including parallel skeleton edges and bridges. With a K₂,₃ block a monochromatic connector matching requires six.

[Cube-cover cuts](cube-cover-cuts.md) excludes every punctured finite cover of the cube, Petersen graph or Heawood graph from a minimum-order counterexample. A parity test determines exactly when cube-cover vertex replacements give a cube cover, including a sharp four-or-five classification for full replacement.

[Local insertion using a spare color](separated-attachments.md) restores a deleted cubic vertex from a star five-coloring when its old neighbors are pairwise at distance at least six, and handles arbitrarily many separated attachments and cube-cover punctures.

[Closer insertion sites and sharp edit bounds](close-insertion.md) restores a cubic vertex from five colors at separation four, handles a common pentagon pair, and proves two old-edge changes are optimal at separation six.

[Insertion from six colors](six-color-insertion.md) gives a sharp two-edit bound with different local vacancies and classifies the list sizes that guarantee simultaneous insertion. [Tree obstructions](six-list-trees.md) realize both failing boundary cases at arbitrary repair radius.

[Rare colors at large girth](rare-color-tree.md) shows that girth at least 4m+8 suffices if a cubic-vertex deletion has a six-coloring with a color used at most m times. [Forest deletion bound](forest-deletions.md) shows that girth at least 7k+1 suffices if deleting k vertices leaves a star five-coloring.

[Forest attachment with independent vacancies](independent-vacancies.md) needs one transfer per terminal and forces six colors in successive forward neighborhoods along one path in a high-girth minimum counterexample.

[Dense cube colorings](dense-cube.md) realize all six colors within three levels in every direction at arbitrarily large girth, with exact edit distances to four and five colors.

[Locally strong insertion](strong-insertion.md) restores a cubic vertex with at most one old-edge edit when its four-separated neighbors have strongly colored four-level neighborhoods. A 14-edge forest proves the edit bound sharp.

[Mixed forest repair](mixed-forest-repair.md) combines locally strong and locally vacant terminals in any tree. For m≥1, girth at least 4m+8 suffices if a cubic-vertex deletion has a star six-coloring with at most m bichromatic three-edge paths. [Prescribed cut colors](strong-prescriptions.md) handle an arbitrary star-colored inside with sufficiently separated locally strong exterior terminals.
