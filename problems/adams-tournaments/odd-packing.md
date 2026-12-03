# Odd cycle packings and reversals inside a module

Let $H$ be a tournament on $m$ vertices. Let $h_j$ count ordered lists of $j$ disjoint nonempty directed simple paths, allowing unused vertices. Put $h_0=1$. For a nonnegative integer $k$, let $Z_H(k)$ count placements in $k$ labelled path slots with empty slots permitted. Then
$$Z_H(k)=\sum_{j=0}^k\binom kj h_j
=\sum_{\mathcal P}(2k)^{|\mathcal P|}(k+1)^{m-|V(\mathcal P)|},$$
where the second sum runs over unordered packings of vertex-disjoint simple directed odd cycles of length at least three. It includes the empty packing.

To verify the second equality, first assign a vertex subset to each slot, with the subsets disjoint. In each subset count Hamilton paths by the Grinberg–Stanley tournament formula: each packing of disjoint nontrivial directed odd cycles contributes two to the power of the number of cycles, with all other vertices fixed points. An empty subset has one empty ordering. Multiplying the slot counts, choose the union of the cycle packings first. Each cycle has $k$ possible slots, and every remaining vertex may independently be unused or assigned to one of the $k$ slots. This proves the identity. [Grinberg and Stanley, Theorem 1.39 and the one-variable specialization](https://arxiv.org/pdf/2307.05569)

For a reversal at $e$, cancel the packings that avoid $e$. In every remaining packing a unique odd cycle $C$ uses $e$. On its complement all arcs are unchanged, giving the identity
$$\Delta Z_H(k)=2k\sum_C \epsilon_C Z_{H-V(C)}(k),$$
where $C$ ranges over gained and destroyed odd cycles through the pair, with signs $+1,-1$. Inverting the first display by finite differences gives each $\Delta h_j$. More explicitly each signed term has a **nonnegative** coefficient in $\Delta h_j$: choose the slot of $C$, place a packing on the remainder and assign the singleton vertices, requiring every named slot to be occupied. Each cycle contributes its factor two. This direct nonempty-slot interpretation also holds on each specified set of occupied vertices by omitting the unused option.

In particular, if on every odd vertex subset containing the endpoints the reversal weakly decreases the number of directed Hamilton cycles on that subset, then all ordered path-tuple counts weakly decrease, separately at every occupancy size. The coefficient of a given marked cycle depends only on its vertex set, because the slot choices and the remaining tournament are then fixed. The [module decomposition](universal-module.md) therefore makes every mixed-cycle length weakly decrease in **every** surrounding tournament where $H$ is a module. To deduce total descent one must additionally compare cycles internal to $H$, including its even cycles. The packing identity does not on its own force a suitable edge for every tournament.

[Direct ordered-word and odd-packing replay](odd-packing.py) · [Results through five labelled vertices](odd-packing.txt)

## Reflected triangles in arbitrary surroundings

All three reversals of a [reflected triangle](reflected-triangle.md) retain their exact lengthwise loss formula in every tournament containing $H$ as a module. This allows arbitrarily many exterior vertices with arbitrary orientations among themselves and arbitrary uniform incidences with $H$. The exterior need not admit any symmetry.

Here is a direct bijection that also covers reflections which permute odd-cycle supports. For a created cycle contained in $H$, use the original reflection proof. A created cycle meeting the exterior uses the flipped edge and uses neither of the other two triangle edges, since they would clash at their shared endpoint. Fix its exterior vertices in cyclic order, rooted at the least exterior label. In every maximal run inside $H$, apply the arc-reversing permutation of the partially oriented module to all vertices and reverse their order. The boundary edges still exist by uniform adjacency. Simplicity is preserved, the marked edge now has its original orientation, and both other triangle edges are still absent since the three triangle vertices are fixed individually. Applying the inverse permutation and reversing all runs recovers the created cycle. This pairs the gains at each length with exactly the destroyed cycles using no second triangle edge. Hence the net loss equals the number of old cycles containing the tested edge and another triangle edge, also for the full ambient tournament. In particular every reversal loses at least the original triangle.

## A congruence independent of the exterior paths with two or more runs

Let $T$ contain the module $H$, and let $b_1$ count nonempty exterior paths starting at a vertex beaten by $H$ and ending at one beating $H$. Write $C$ for the total number of simple directed cycles. Let $J(H)$ count directed Hamilton cycles if $m$ is odd and at least three, and put $J(H)=0$ otherwise. Every internal arc reversal satisfies
$$\Delta C(T)\equiv\Delta C(H)+2b_1\Delta J(H)\pmod4.$$
In particular an even-sized module has the same total reversal change modulo four in every ambient tournament as it has in isolation.

Indeed $h_j/j!$ counts unordered sets of disjoint paths. Sum over unordered partitions of the occupied vertices into $j$ nonempty blocks. The factor for each block is its Hamilton-path count, which is odd by the packing formula. Thus the parity of $h_j/j!$ depends only on $m,j$, and $2j!$ divides $\Delta h_j$. The exterior ordered tuple count $b_j$ is likewise divisible by $j!$. Each mixed contribution $b_j\Delta h_j/j$ for $j\ge2$ is consequently divisible by four. For $j=1$ the signed packing formula gives $\Delta h_1=\Delta Z_H(1)$; the constant empty-slot contribution cancels. For a nonempty residual tournament $R$, $Z_R(1)$ is even, because the empty packing contributes $2^{|R|}$ and each nonempty packing contributes an even number. For an empty remainder $Z(1)=1$. Therefore only spanning odd cycles contribute modulo four, proving the congruence.

[Ambient congruence checker](odd-packing-ambient.py) · [Recount transcript](odd-packing-ambient.txt)

A separate Codex reviewer checked the packing specialization, the fixed-support condition, and the run-by-run bijection. The ambient checker also compares the exact lengthwise formula on 192 reflected-module reversals.
