# A sharper module-size bound from short paths

Let h_j count ordered j-tuples of vertex-disjoint nonempty directed paths in an arbitrary m-vertex tournament. Unused vertices and singleton paths are allowed, and h₀=1. If m≥(√8−1)k then **h_k>h_(k−1)** for k≥1.

Consequently, let M be a proper module of a strong tournament and t the matching number of the arcs from vertices beaten by M to vertices beating M. Some such arc decreases the full simple-cycle count if |M|≥(√8−1)t. This follows from the [module matching injection](module-matching.md), since the tuple inequality then holds for every k≤t. Strong connectivity makes the exceptional arc set nonempty. In any strong counterexample every proper nonempty module must therefore have size strictly less than (√8−1)/(√8+1) times the order, because 2t≤n−|M|. In particular a single chain occupying a larger fraction forces descent regardless of the other chain sizes or orientations, provided it is a module. This bound complements the [previous finite-size bound](module-tuple-bound.md), which can be sharper at small t.

## Counting failed joins

For an unordered k-path collection let l and d be the numbers of singleton and two-vertex paths, and D the number of ordered pairs of distinct paths whose last-to-first join fails. By the [marked-input identity](module-tuple-bound.md), if the collection is uniform its expected inverse multiplicity over orderings is
$$
(m-k+1)h_{k-1}/h_k=k-1+\mathbb E[l-D]/k .
$$
Indeed one can split a path before a marked noninitial vertex, or append a marked unused vertex as the final singleton. In reverse one may remove a final singleton or join any consecutive pair whose join exists.

Condition on the paths with at least three vertices, the union of vertices in the shorter paths, and the values l,d. All partitions of this short-vertex set into l singletons and d pairs are equally frequent: each pair has exactly one orientation as a path. Singleton pairs give one failed order each.

For a singleton and a two-vertex path, their three vertices are uniform within that short-vertex set and each vertex is equally likely to be the singleton. A transitive triple gives four failures over the three choices (two when the singleton is the middle vertex, one for each extreme), and a cyclic triple gives zero. At least half the triples in any tournament of size at least four are transitive: on each four-set count triples by their source using the four outdegrees and double count. Thus the average is at least 2/3 per combination. In using this estimate below assume k≥4 and m≤2k. If l,d are both positive and the short-vertex set has size only three, then l=d=1 and 2l+d=3<k, contrary to 2l+d≥3k−m≥k.

For two two-vertex paths, conditional on their four vertices their unordered pairing is uniform among the three matchings. If both joins work, the two paths are opposite edges of a directed four-cycle. A four-vertex tournament has at most one such cycle: after labeling a cycle 1→2→3→4→1, each of the two remaining undirected four-cycles contains two of these four arcs whose fixed orientations conflict with traversing it in either direction. A single directed cycle supports only two of the three matchings as pairs of opposite edges. At least one matching therefore incurs a failure, giving an average of at least 1/3. These averages can be summed without independence. In particular
$$
\mathbb E[D\mid l,d]\ge {l\choose2}+2ld/3+{d\choose2}/3 .
$$

The quadratic part on the right is ((2l+d)²−l²)/6 ≥ (2l+d)²/8, since l≤(2l+d)/2. The remaining linear correction after subtracting l is −3l/2−d/6≥−3k/2. Each longer path uses at least three vertices, giving 2l+d≥3k−m. For m≤2k this proves
$$
\mathbb E[D-l]\ge (3k-m)^2/8-3k/2.
$$
The marked-input identity now gives strict increase provided
$$ m-2k+\tfrac12+(3k-m)^2/(8k)>0. $$
The left side is increasing on [(√8−1)k,2k] and equals 1/2 at the left endpoint. For m≥2k the original inverse multiplicity is at most k and m−k+1>k. For k≤3 the integer hypothesis already gives m≥2k. This completes the argument.

The [check](module-short-paths.py) enumerates all three- and four-vertex orientations. It also compares direct word-and-cut counts against inclusion-exclusion for a chain and a chain with its extreme arc reversed. For the chain each vertex chooses a named path or the unused class, with every named path required. For the changed arc, delete the configurations where it was used and add those with its reversed orientation: the distinguished path now has two optional increasing segments around its marked arc. This gives exact large tests beyond the former threshold. Run `python3 module-short-paths.py | diff - module-short-paths.txt`. [Transcript](module-short-paths.txt)
