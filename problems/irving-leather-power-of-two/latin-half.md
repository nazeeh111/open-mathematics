# The maximum over Latin profiles of order eight

**Every Latin stable-marriage profile of order eight has at most 268 stable matchings, and the canonical XOR profile attains 268.** Here a Latin profile is a Latin square of common round labels 0 through 7. Men prefer smaller labels and women prefer larger labels. Consequently the ranks of a pair, counted from one on each side, sum to nine. [A351413](https://oeis.org/A351413) uses the Latin stable marriage terminology. [Borodin et al., §6.1](https://arxiv.org/html/2108.02654) call the complementary-rank condition *pseudo-Latin* and distinguish it from their broader mutually Latin condition. Its unrestricted counterpart permits independent rank tables. The upper bound below is a finite exhaustive computation; the [XOR certificate](schedules/best.json) contains both complete rankings and all 268 distinct stable matchings for the lower bound.

## Stable matchings as nested subsets

For each round t, let p(t) be its bijection from men to women. In a stable matching let S(t) be the men matched at rounds at least t, and W(t) the women matched at rounds at least t. Each assigned pair has a common round, so the sets have equal sizes. For 1 ≤ t ≤ 7,

$$p(t-1)(S(t))=p(t)(S(t))=W(t).$$

To prove the first equality with W(t), take a man in S(t) and his round t−1 partner. He strictly prefers her to his assignment. If her assigned round were below t−1 she would strictly prefer him. Equality to t−1 would make the pair assigned, contradicting his membership in S(t). Thus she belongs to W(t), and the cardinalities give equality. For his round t partner, the claim holds immediately if he is assigned in round t. If his assigned round exceeds t, he strictly prefers her, so a woman assigned below t would block with him.

It follows that S(t) is a union of cycles of the relative permutation p(t−1)⁻¹ p(t). Conversely, choose descending S(1) through S(7) with this property and set S(0) to the full set and S(8) to the empty set. The displayed equality defines W(t), with analogous endpoints. As S(t+1) is contained in S(t), its image under p(t) gives W(t+1) contained in W(t). Now assign the men in S(t) minus S(t+1) by p(t), bijectively to W(t) minus W(t+1). Any man preferring an edge of round s is in S(s+1), whose image by p(s) lies in W(s+1). Its woman prefers her assignment. This gives mutually inverse maps between stable matchings and nested choices of unions.

## Splitting at the middle transition

Let G be the union of the first four perfect matchings and let its bipartite complement H consist of the last four. Both have degree four on each vertex. Fix the boundary matchings p in G and q in H. List each ordered four-factor decomposition of G ending at p and each decomposition of H ending at q in **reverse chronological order**. For a half with cycle partitions A, B, C in its displayed order, let f(S) count nested selections of omitted men from its three layers, growing toward the middle, with the final omission contained in S. Formally begin with f₀(S)=1 and, for the next partition D, use

$$f_{i+1}(S)=\sum_{T\subseteq S,\ T\text{ a union of blocks of }D} f_i(T).$$

Each selected union T fixes exactly the outer choices counted by fᵢ(T). For the reversed half, the omissions in this counting convention become the **included** sets in original time. Fix the omitted part S of the middle transition, any union of cycles of p⁻¹q. The left half contributes f(S) and the right half contributes g(Sᶜ), giving the full count by summing their products over these S.

Both endpoints of each transition are edge-disjoint, so there are at most four cycles. The representation of f therefore stores at most sixteen values, since it depends on S only through the cycles of the third transition fully contained in S. The [C++ computation](latin-half.cpp) evaluates the three subset sums exactly. For each fixed p, it takes pointwise maxima over f and analogously for q. Their product sum is an upper bound even if different summands use different halves. When it exceeds 268, the program evaluates the join exactly. It forms the vector of f on central cycle unions for each decomposition at p, retaining the componentwise maximal vectors, and does the same at q. Nonnegative coordinates imply that deleting a dominated vector preserves the maximum. It takes the largest product sum across the retained vectors. The incumbent starts at the independently witnessed lower bound of 268.

## Graph coverage and replay

The [generator](latin-half-graphs.py) builds a representative of every bipartite middle graph up to independent relabeling on each shore. It appends a four-element row at each step, discarding only column degrees that cannot finish at four. Relabeling a prefix never affects whether a new row can be appended. Sorted intersection signatures on each shore restrict the isomorphism comparisons. Within a signature class the generator tests row bijections and compares multisets of column projections after each mapped row. At full depth equal column multisets are necessary and sufficient for an isomorphism. The number of retained graphs after 1 through 8 rows is 1, 5, 21, 131, 518, 1225, 951, 194.

For a given graph the C++ program tests every permutation for membership as a perfect matching. Given three disjoint factors its fourth is the remaining graph. Enumerating all choices in order gives every ordered decomposition. Each ordered left/right pair defines a distinct labeled Latin square for that middle graph. The [mass check](latin-half-mass.py) independently computes the orbit size of every middle graph by counting its automorphisms and verifies their sum against a direct dynamic program for labeled regular matrices. It also divides the population of labeled ordered squares by 8!7! to obtain the number with first row and column standardized.

The [population check](latin-half-mass.txt) recovers 116,963,796,250 labeled middle graphs and 108,776,032,459,082,956,800 labeled Latin squares, or 535,281,401,856 reduced squares. Across the 194 representatives the computation covers 13,556,988 endpoint pairs. Only graphs 1, 8, and 190 require exact vector comparisons, for 13,824, 16, and 16 endpoint pairs respectively. Every refined comparison stays at or below 268.

From this directory, reproduce the [graph representatives](latin-half-graphs.txt), [per-graph bounds](latin-half-results.txt), and the population checks:

```sh
python3 latin-half-graphs.py > latin-half-graphs.local
cmp latin-half-graphs.txt latin-half-graphs.local
c++ -std=c++17 -O3 latin-half.cpp -o latin-half.local
./latin-half.local < latin-half-graphs.local > latin-half-results.local
cmp latin-half-results.txt latin-half-results.local
python3 latin-half-mass.py
```

The results columns give the graph index, ordered decompositions of G and H, largest pointwise upper bound, number of endpoint pairs requiring refinement, and the running maximum. The pointwise bound can exceed the actual count.
